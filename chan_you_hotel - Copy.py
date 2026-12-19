"""
Chan You Hotel - Reservation System (Prototype)
CSF21803 Software Development Fundamental - Group Project

Run the app:    python chan_you_hotel.py
Run the tests:  python chan_you_hotel.py --test

Demo logins: guest / guest123     admin / admin123
Photos (optional): create a 'photos' folder next to this file with
    front_pg.png,
    single.png, couple.png, family.png, presidential.png,
    pool.png, gym.png, mini bar.png, rooftop lounge.png, rapidkl_airport.png
Card photos are displayed in a uniform 280 x 180 box.
front_pg.png fills/fits the login page as a smooth responsive background.
"""

import base64
import math
import os
import struct
import sys
import tkinter as tk
import zlib
from tkinter import ttk, messagebox, simpledialog
from datetime import date, datetime, timedelta

try:
    from PIL import Image, ImageTk, ImageEnhance, ImageFilter
    PIL_OK = True
    _RESAMPLE = getattr(Image, "Resampling", Image).BICUBIC
    _LANCZOS = getattr(Image, "Resampling", Image).LANCZOS
except Exception:
    PIL_OK = False
    _RESAMPLE = None
    _LANCZOS = None

# ============================ CONSTANTS ============================
HOTEL_NAME = "Chan You Hotel"
HOTEL_CITY = "Kuala Lumpur"
DATE_FMT = "%Y-%m-%d"
PHOTO_DIR = "photos"
PHOTO_WIDTH = 280
PHOTO_HEIGHT = 180
LOGIN_BG_KEY = "front_pg"
MIN_PASSWORD_LENGTH = 6
LONG_STAY_MIN_NIGHTS = 3

ROOM_TYPES = ["Single", "Couple", "Family", "Presidential"]
ROOM_RATE = {"Single": 180, "Couple": 260, "Family": 380, "Presidential": 980}      # RM per night
ROOM_MAX_GUESTS = {"Single": 2, "Couple": 2, "Family": 5, "Presidential": 4}

# Array / pool of room numbers for each room group
ROOM_NUMBERS = {
    "Single": ["101", "102", "103", "104"],
    "Couple": ["201", "202", "203"],
    "Family": ["301", "302"],
    "Presidential": ["401"],
}

ROOM_BLURB = {
    "Single": "Compact and cosy for solo travellers.",
    "Couple": "A romantic retreat with a city view.",
    "Family": "Two-bedroom suite with room to spread out.",
    "Presidential": "Our finest suite with a private lounge.",
}
PACKAGES = {"Room Only": 0, "Breakfast": 40, "Breakfast + Spa": 120}                # RM per guest per night
OFFERS = {"No offer": 0, "Early Bird (10% off)": 10, "Long Stay (15% off, 3+ nights)": 15}

# Show ALL rooms in Featured rooms
FEATURED = ["Single", "Couple", "Family", "Presidential"]

# Featured facility cards: (display title, photo key, description)
FACILITY_HIGHLIGHTS = [
    ("Infinity pool", "pool", "Unwind with panoramic city views on the rooftop."),
    ("Gym", "gym", "Stay on track with modern fitness equipment."),
    ("Mini bar", "mini bar", "Refresh with drinks and snacks stocked in your room."),
    ("Rooftop lounge", "rooftop lounge", "Relax with evening drinks and skyline views."),
    ("RapidKL airport", "rapidkl_airport", "Convenient airport transfer and transit access."),
]

FACILITIES = ["Infinity pool", "Free Wi-Fi", "24-hour front desk", "Airport shuttle", "Rooftop lounge", "Gym"]
AMENITIES = ["Air conditioning", "Smart TV", "Rain shower", "Mini bar", "Nespresso machine", "In-room safe"]
WELCOME_PARAGRAPHS = [
    "Welcome to Chan You Hotel, your perfect destination for comfort, relaxation, and memorable experiences. "
    "We are dedicated to providing our guests with a pleasant and enjoyable stay through comfortable "
    "accommodation, quality facilities, and friendly customer service.",
    "From the moment you arrive until the end of your stay, we strive to make every experience convenient, "
    "comfortable, and unforgettable.",
    "Stay with us. Relax with confidence. Experience the difference at Chan You Hotel.",
]
AUTO_THANK_YOU = "Thank you for your rating and room report! Our team will review your feedback shortly."

# Colours and fonts
NAVY, NAVY_HOVER, GOLD, GOLD_HOVER = "#0B1F3A", "#162E52", "#C9A227", "#B38F1F"
BG, CARD, CHOSEN, LINE = "#F4F6FA", "#FFFFFF", "#FBF3D5", "#E5E7EB"
TEXT, MUTED, DANGER = "#1F2937", "#6B7280", "#9B1C1C"
F_BODY = ("Segoe UI", 10)
F_SMALL = ("Segoe UI", 9)
STATUS_COLORS = {                       # (background, text)
    "Pending": ("#FDF1D0", "#7A5A00"),
    "Confirmed": ("#D9F5E6", "#0F6B42"),
    "Checked In": ("#DBEAFE", "#1E40AF"),
    "Checked Out": ("#E5E7EB", "#374151"),
    "Cancelled": ("#FDE2E2", "#9B1C1C"),
}
REPORT_COLORS = {
    "Pending": ("#FDF1D0", "#7A5A00"),
    "Resolved": ("#D9F5E6", "#0F6B42"),
}

# In-memory data store (a real system would use a database)
DB = {
    "users": {
        "admin": {"password": "admin123", "role": "admin", "email": "admin@chanyouhotel.com"},
        "guest": {"password": "guest123", "role": "guest", "email": "guest@example.com"},
    },
    "pending_admins": [],   # Waiting Assign queue from the Register flow
    "bookings": [],
    "reviews": [],
}


# ============================ LOGIC (no GUI) ============================
def luhn_ok(number):
    """Check a card number with the Luhn algorithm (catches most typos)."""
    total = 0
    for i, ch in enumerate(reversed(number)):
        d = int(ch)
        if i % 2 == 1:
            d *= 2
            if d > 9:
                d -= 9
        total += d
    return total % 10 == 0


def parse_expiry(text):
    """Turn 'MM/YY' into (year, month), or None if it is not valid."""
    try:
        month_text, year_text = text.strip().split("/")
        month, year = int(month_text), 2000 + int(year_text)
    except ValueError:
        return None
    if not 1 <= month <= 12:
        return None
    return (year, month)


def parse_ui_date(text):
    """Parse YYYY-MM-DD or YYYY-M-D with a strict 4-digit year. Returns date or None."""
    parts = text.strip().split("-")
    if len(parts) != 3:
        return None
    if not all(p.isdigit() for p in parts):
        return None
    year, month, day = int(parts[0]), int(parts[1]), int(parts[2])
    if not (1000 <= year <= 9999) or not (1 <= month <= 12) or not (1 <= day <= 31):
        return None
    try:
        return date(year, month, day)
    except ValueError:
        return None


def photo_variants(key):
    """Return candidate .png filenames for a photo key (spaces/underscores/hyphens)."""
    base = key.strip().lower()
    forms = {
        base,
        base.replace(" ", "_"),
        base.replace(" ", ""),
        base.replace(" ", "-"),
        base.replace("_", " "),
        base.replace("_", ""),
        base.replace("_", "-"),
        base.replace("-", " "),
        base.replace("-", "_"),
        base.replace("-", ""),
    }
    return [form + ".png" for form in sorted(forms)]


def validate_contact(name, email, phone):
    errors = []
    if not name.strip():
        errors.append("Full name is required.")
    if "@" not in email or "." not in email.split("@")[-1]:
        errors.append("Enter a valid email address.")
    digits = "".join(ch for ch in phone if ch not in " -().").lstrip("+")
    if not digits.isdigit() or len(digits) < 8:
        errors.append("Enter a valid phone number.")
    return errors


def validate_payment(card_text, expiry_text, cvv, today):
    """Demo checks only. A real system would send this to a payment provider."""
    errors = []
    card = card_text.replace(" ", "")
    if not card.isdigit() or not 13 <= len(card) <= 19 or not luhn_ok(card):
        errors.append("Card number is not valid.")
    expiry = parse_expiry(expiry_text)
    if expiry is None:
        errors.append("Expiry must be in MM/YY format.")
    elif expiry < (today.year, today.month):
        errors.append("This card has expired.")
    if not cvv.isdigit() or len(cvv) not in (3, 4):
        errors.append("CVV must be 3 or 4 digits.")
    return errors


def validate_booking(form, today):
    """Return a list of error messages. An empty list means the booking is valid."""
    errors = []
    if not form["name"]:
        errors.append("Guest name is required.")
    if form["adults"] < 1:
        errors.append("At least one adult is required.")
    if form["children"] < 0:
        errors.append("Number of children cannot be negative.")
    if form["room"] not in ROOM_TYPES:
        errors.append("Please choose a valid room type.")
    else:
        max_guests = ROOM_MAX_GUESTS[form["room"]]
        if form["adults"] + form["children"] > max_guests:
            errors.append(f"A {form['room']} room holds at most {max_guests} guests.")
    if form["package"] not in PACKAGES:
        errors.append("Please choose a valid package.")
    if form["offer"] not in OFFERS:
        errors.append("Please choose a valid offer.")
    if form["check_in"] < today:
        errors.append("Check-in date cannot be in the past.")
    if form["check_out"] <= form["check_in"]:
        errors.append("Check-out must be after check-in.")
    return errors


def nights_between(check_in, check_out):
    return (check_out - check_in).days


def price_quote(room, nights, adults, children, package, offer):
    """Calculate the price breakdown in RM."""
    guests = adults + children
    room_cost = ROOM_RATE[room] * nights
    package_cost = PACKAGES[package] * guests * nights
    discount_pct = OFFERS[offer]
    if offer.startswith("Long Stay") and nights < LONG_STAY_MIN_NIGHTS:
        discount_pct = 0  # this offer only applies to longer stays
    discount = (room_cost + package_cost) * discount_pct / 100
    total = room_cost + package_cost - discount
    return {"room": room_cost, "package": package_cost, "discount": discount, "total": total}


def booking_total(booking):
    return price_quote(booking["room"], booking["nights"], booking["adults"],
                       booking["children"], booking["package"], booking["offer"])["total"]


def free_room_numbers(bookings, room, check_in, check_out, ignore_id=None):
    """Return the room numbers of this type that are free for the given dates."""
    taken = set()
    for b in bookings:
        if b["status"] == "Cancelled" or b["room"] != room or b["id"] == ignore_id:
            continue
        if b["check_in"] < check_out and check_in < b["check_out"]:
            taken.add(b.get("room_no"))
    return [number for number in ROOM_NUMBERS[room] if number not in taken]


def pick_room_number(bookings, room, free_numbers):
    """
    Pick a room number from the room group's array.
    Prefers numbers with the fewest active bookings so new users get another
    number instead of always reusing the first array element.
    """
    if not free_numbers:
        return None
    usage = {num: 0 for num in ROOM_NUMBERS[room]}
    for b in bookings:
        if b["status"] == "Cancelled" or b["room"] != room:
            continue
        num = b.get("room_no")
        if num in usage:
            usage[num] += 1
    array_order = {num: i for i, num in enumerate(ROOM_NUMBERS[room])}
    return min(free_numbers, key=lambda num: (usage.get(num, 0), array_order.get(num, 999)))


def rooms_left(bookings, room, check_in, check_out, ignore_id=None):
    return len(free_room_numbers(bookings, room, check_in, check_out, ignore_id))


def make_booking(bookings, form, owner):
    errors = validate_booking(form, date.today())
    free = []
    if not errors:
        free = free_room_numbers(bookings, form["room"], form["check_in"], form["check_out"])
        if not free:
            errors.append(f"Sorry, no {form['room']} rooms are free on those dates.")
    if errors:
        return None, errors
    booking_id = max((b["id"] for b in bookings), default=0) + 1
    room_no = pick_room_number(bookings, form["room"], free)
    booking = {**form, "id": booking_id, "reference": f"CYH-{booking_id:04d}",
               "room_no": room_no, "owner": owner, "status": "Pending", "paid": False,
               "nights": nights_between(form["check_in"], form["check_out"])}
    booking["total"] = booking_total(booking)
    bookings.append(booking)
    return booking, []


def confirm_booking(booking):
    """Admin: Booking Confirm (Pending -> Confirmed)."""
    if booking["status"] != "Pending":
        return [f"Booking is already {booking['status']}."]
    booking["status"] = "Confirmed"
    return []


def confirm_check_in(booking):
    """Admin: Check-in Confirm (Confirmed -> Checked In)."""
    if booking["status"] != "Confirmed":
        return [f"Check-in requires a Confirmed booking (currently {booking['status']})."]
    booking["status"] = "Checked In"
    return []


def confirm_check_out(booking):
    """Admin: Check-out Confirm (Checked In -> Checked Out)."""
    if booking["status"] != "Checked In":
        return [f"Check-out requires a Checked In booking (currently {booking['status']})."]
    booking["status"] = "Checked Out"
    return []


def change_dates(bookings, booking, new_check_in, new_check_out, keep_status=False):
    """Move a booking's dates. Guests reset to Pending; admins can keep status."""
    if booking["status"] in ("Cancelled", "Checked Out"):
        return ["Cancelled or checked-out bookings cannot be edited."]
    form = {**booking, "check_in": new_check_in, "check_out": new_check_out}
    errors = validate_booking(form, date.today())
    if errors:
        return errors
    free = free_room_numbers(bookings, booking["room"], new_check_in, new_check_out,
                             ignore_id=booking["id"])
    if not free:
        return [f"No {booking['room']} rooms are free on those new dates."]
    if booking["room_no"] not in free:
        booking["room_no"] = pick_room_number(bookings, booking["room"], free)
    booking.update(check_in=new_check_in, check_out=new_check_out,
                   nights=nights_between(new_check_in, new_check_out))
    booking["total"] = booking_total(booking)
    if not keep_status:
        booking["status"] = "Pending"  # edited bookings need re-confirmation
    return []


def add_review(reviews, name, rating_text, comment):
    """Add a guest room report/rating and attach an automatic thank-you reply."""
    errors = []
    try:
        rating = int(rating_text)
    except ValueError:
        return None, ["Rating must be a whole number."]
    if not 1 <= rating <= 5:
        errors.append("Rating must be between 1 and 5.")
    if not comment.strip():
        errors.append("Please write a short report about the room.")
    if errors:
        return None, errors
    review = {
        "name": name,
        "rating": rating,
        "comment": comment.strip(),
        "status": "Pending",
        "hotel_reply": AUTO_THANK_YOU,
    }
    reviews.append(review)
    return review, []


def average_rating(reviews):
    if not reviews:
        return 0
    total = 0
    for r in reviews:
        total += r["rating"]
    return total / len(reviews)


def add_user(users, username, password, role, email=""):
    errors = []
    username = username.strip()
    if not username:
        errors.append("Username is required.")
    elif username in users:
        errors.append("That username already exists.")
    if len(password) < MIN_PASSWORD_LENGTH:
        errors.append(f"Password must be at least {MIN_PASSWORD_LENGTH} characters.")
    if role not in ("guest", "admin"):
        errors.append("Role must be guest or admin.")
    if not errors:
        users[username] = {"password": password, "role": role, "email": email.strip()}
    return errors


def register_guest(users, username, password, confirm):
    """Public guest self-registration. Always creates a 'guest' role account."""
    if password != confirm:
        return ["Passwords do not match."]
    return add_user(users, username, password, "guest")


def register_account(users, pending_admins, name, email, password, confirm, want_admin=False):
    """
    Flowchart Register Page:
    - Validates Name, Gmail, Password.
    - If want_admin is False -> creates guest account (goes to Login Page).
    - If want_admin is True  -> adds to Waiting Assign queue for an Admin to assign.
    Returns (status, errors) where status is 'guest' or 'waiting' or None.
    """
    errors = []
    name = name.strip()
    email = email.strip()
    if not name:
        errors.append("Name / username is required.")
    if "@" not in email or "." not in email.split("@")[-1]:
        errors.append("Enter a valid Gmail / email address.")
    if len(password) < MIN_PASSWORD_LENGTH:
        errors.append(f"Password must be at least {MIN_PASSWORD_LENGTH} characters.")
    if password != confirm:
        errors.append("Passwords do not match.")
    if errors:
        return None, errors

    if want_admin:
        if name in users:
            return None, ["That username already exists."]
        if any(p["username"].lower() == name.lower() for p in pending_admins):
            return None, ["That admin request is already Waiting Assign."]
        pending_admins.append({"username": name, "email": email, "password": password,
                               "status": "Waiting Assign"})
        return "waiting", []
    else:
        errs = add_user(users, name, password, "guest", email=email)
        if errs:
            return None, errs
        return "guest", []


def assign_pending_admin(users, pending_admins, username):
    """Admin action: assign a Waiting Assign request as a new admin."""
    for i, req in enumerate(pending_admins):
        if req["username"] == username:
            if username in users:
                pending_admins.pop(i)
                return ["That username already exists."]
            users[username] = {"password": req["password"], "role": "admin",
                               "email": req.get("email", "")}
            pending_admins.pop(i)
            return []
    return ["Pending admin request not found."]


# ============================ TESTS ============================
def run_tests():
    today = date(2026, 12, 14)
    results = []

    def check(tc, description, condition):
        results.append((tc, description, "PASS" if condition else "FAIL"))

    base = {"name": "Ali", "adults": 2, "children": 1, "room": "Family",
            "check_in": date(2026, 12, 20), "check_out": date(2026, 12, 23),
            "package": "Breakfast", "offer": "No offer"}

    # TC01 - valid input
    check("TC01", "Valid family booking is accepted", validate_booking(base, today) == [])

    # TC02 - expected output: Single, 2 nights, 1 guest, breakfast = 360 + 80
    quote = price_quote("Single", 2, 1, 0, "Breakfast", "No offer")
    check("TC02", "Single 2 nights + breakfast = RM 440", quote["total"] == 440)

    # TC03 - boundary: Family allows exactly 5 guests, not 6
    at_max = {**base, "adults": 4, "children": 1}
    over_max = {**base, "adults": 5, "children": 1}
    check("TC03", "Family allows exactly 5 guests (6 rejected)",
          validate_booking(at_max, today) == [] and validate_booking(over_max, today) != [])

    # TC04 - invalid input: check-out before check-in
    bad_dates = {**base, "check_out": date(2026, 12, 18)}
    check("TC04", "Check-out before check-in is rejected",
          "Check-out must be after check-in." in validate_booking(bad_dates, today))

    # TC05 - different input: the single Presidential suite cannot be double-booked
    existing = [{**base, "id": 1, "room": "Presidential", "room_no": "401", "status": "Confirmed",
                 "check_in": date(2026, 12, 20), "check_out": date(2026, 12, 23)}]
    overlap = rooms_left(existing, "Presidential", date(2026, 12, 22), date(2026, 12, 25))
    back_to_back = rooms_left(existing, "Presidential", date(2026, 12, 23), date(2026, 12, 25))
    check("TC05", "Overlapping dates are blocked; back-to-back stays allowed",
          overlap == 0 and back_to_back == 1)

    # TC06 - offer rule: Long Stay must not apply to a 2-night stay
    no_discount = price_quote("Single", 2, 1, 0, "Room Only", "Long Stay (15% off, 3+ nights)")
    check("TC06", "Long Stay offer ignored for 2 nights", no_discount["total"] == 360)

    # TC07 - room numbers: an overlapping Single booking gets a different room number
    free = free_room_numbers(
        [{**base, "id": 1, "room": "Single", "room_no": "101", "status": "Confirmed",
          "check_in": date(2026, 12, 20), "check_out": date(2026, 12, 23)}],
        "Single", date(2026, 12, 21), date(2026, 12, 22))
    check("TC07", "Overlapping Single stay skips room 101", "101" not in free and len(free) == 3)

    # TC08 - phone with punctuation is accepted
    check("TC08", "Phone '(03) 1234-5678' accepted",
          validate_contact("Ali", "ali@example.com", "(03) 1234-5678") == [])

    # TC09 - admin date change keeps Confirmed status
    future_in = date.today() + timedelta(days=30)
    future_out = date.today() + timedelta(days=33)
    admin_bookings = []
    form9 = {**base, "check_in": future_in, "check_out": future_out}
    b9, errs9 = make_booking(admin_bookings, form9, "guest")
    errors9 = []
    if not errs9:
        b9["status"] = "Confirmed"
        errors9 = change_dates(admin_bookings, b9,
                               future_in + timedelta(days=10),
                               future_out + timedelta(days=10),
                               keep_status=True)
    check("TC09", "Admin date change keeps Confirmed",
          not errs9 and not errors9 and b9["status"] == "Confirmed")

    # TC10 - guest review auto-attaches thank-you message
    test_reviews = []
    rev, errs_rev = add_review(test_reviews, "guest", "5", "Room was clean and quiet.")
    check("TC10", "Guest review gets automatic thank-you reply",
          not errs_rev and rev is not None and rev.get("hotel_reply") == AUTO_THANK_YOU)

    # TC11 - UI date parsing accepts single-digit month/day and rejects 5-digit years
    check("TC11", "Date parser accepts 2027-1-20 and rejects 20277-1-29",
          parse_ui_date("2027-1-20") == date(2027, 1, 20)
          and parse_ui_date("20277-1-29") is None)

    # TC12 - sequential Single bookings rotate through the room number array
    seq_bookings = []
    seq_nums = []
    for i in range(4):
        f12 = {"name": f"Guest{i}", "adults": 1, "children": 0, "room": "Single",
               "check_in": date(2026, 12, 20) + timedelta(days=i * 3),
               "check_out": date(2026, 12, 22) + timedelta(days=i * 3),
               "package": "Room Only", "offer": "No offer"}
        bk, errs = make_booking(seq_bookings, f12, "guest")
        if not errs:
            seq_nums.append(bk["room_no"])
    check("TC12", "Sequential Single bookings rotate 101→102→103→104",
          seq_nums == ["101", "102", "103", "104"])

    # TC13 - overlapping Single bookings cannot exceed the 4 rooms in the array
    overlap_bookings = []
    ok_count = 0
    for i in range(5):
        f13 = {"name": f"Overlap{i}", "adults": 1, "children": 0, "room": "Single",
               "check_in": date(2026, 12, 20), "check_out": date(2026, 12, 23),
               "package": "Room Only", "offer": "No offer"}
        bk, errs = make_booking(overlap_bookings, f13, "guest")
        if not errs:
            ok_count += 1
    check("TC13", "Only 4 overlapping Single rooms can be booked; 5th rejected",
          ok_count == 4 and len(overlap_bookings) == 4)

    # TC14 - guest self-registration adds guest, rejects mismatch/duplicate
    reg_users = {"admin": {"password": "admin123", "role": "admin"}}
    errs_reg = register_guest(reg_users, "newguest", "secret1", "secret1")
    mismatch = register_guest(reg_users, "otherguest", "secret1", "secret2")
    duplicate = register_guest(reg_users, "newguest", "secret1", "secret1")
    check("TC14", "Guest registration adds guest, rejects mismatch/duplicate",
          errs_reg == [] and "newguest" in reg_users
          and reg_users["newguest"]["role"] == "guest"
          and mismatch != [] and duplicate != [])

    # TC15 - photo filename variants support pool, gym, mini bar, rooftop lounge, rapidkl_airport
    v_mini = photo_variants("mini bar")
    v_roof = photo_variants("rooftop lounge")
    v_rapid = photo_variants("rapidkl_airport")
    check("TC15", "Photo variants cover mini bar, rooftop lounge, rapidkl_airport",
          "mini bar.png" in v_mini and "minibar.png" in v_mini
          and "rooftop lounge.png" in v_roof and "rooftoplounge.png" in v_roof
          and "rapidkl_airport.png" in v_rapid and "rapidkl airport.png" in v_rapid)

    # TC16 - uniform photo display size is configured
    check("TC16", "All PNG photos share one fixed display size (280 x 180)",
          PHOTO_WIDTH == 280 and PHOTO_HEIGHT == 180)

    # TC17 - login background filename variants cover front_pg
    v_front = photo_variants(LOGIN_BG_KEY)
    check("TC17", "Photo variants cover front_pg login background",
          "front_pg.png" in v_front and "front pg.png" in v_front and "frontpg.png" in v_front)

    # TC18 - flowchart flow: admin registration waits, existing admin assigns
    f_users = {"admin": {"password": "admin123", "role": "admin"}}
    f_pending = []
    status_admin, errs_admin = register_account(f_users, f_pending, "newadmin",
                                                "newadmin@example.com", "secret1", "secret1",
                                                want_admin=True)
    assigned = []
    if status_admin == "waiting" and not errs_admin and f_pending:
        assigned = assign_pending_admin(f_users, f_pending, "newadmin")
    check("TC18", "Admin registration waits for Assign New Admin",
          status_admin == "waiting" and len(f_pending) == 0 and assigned == []
          and f_users.get("newadmin", {}).get("role") == "admin")

    # TC19 - SDF(1) admin chain: Booking Confirm -> Check-in Confirm -> Check-out Confirm
    chain_bookings = []
    chain_bk, errs_chain = make_booking(chain_bookings, form9, "guest")
    c1 = confirm_booking(chain_bk) if chain_bk else ["no booking"]
    c2 = confirm_check_in(chain_bk) if chain_bk else ["no booking"]
    c3 = confirm_check_out(chain_bk) if chain_bk else ["no booking"]
    check("TC19", "Admin chain: Booking Confirm → Check-in → Check-out",
          not errs_chain and not c1 and not c2 and not c3
          and chain_bk["status"] == "Checked Out")

    print(f"\n{'TC':<6}{'Description':<62}{'Result'}")
    print("-" * 75)
    for tc, desc, result in results:
        print(f"{tc:<6}{desc:<62}{result}")
    passed = sum(1 for r in results if r[2] == "PASS")
    print(f"\n{passed}/{len(results)} tests passed.")


# ============================ PURE-PYTHON SMOOTH RESIZER (NO PILLOW) ============================
def _decode_png_rgb(path):
    """Decode standard 8-bit RGB/RGBA PNG to (bytearray_rgb, w, h) without Pillow."""
    with open(path, "rb") as f:
        data = f.read()
    if data[:8] != b"\x89PNG\r\n\x1a\n":
        return None, 0, 0
    pos = 8
    width = height = bit_depth = color_type = interlace = None
    idat = bytearray()
    while pos < len(data):
        length = struct.unpack(">I", data[pos:pos + 4])[0]
        ctype = data[pos + 4:pos + 8]
        chunk = data[pos + 8:pos + 8 + length]
        pos += 12 + length
        if ctype == b"IHDR":
            width, height, bit_depth, color_type, _, _, interlace = struct.unpack(">IIBBBBB", chunk)
        elif ctype == b"IDAT":
            idat.extend(chunk)
        elif ctype == b"IEND":
            break
    if not width or bit_depth != 8 or interlace != 0 or color_type not in (2, 6):
        return None, 0, 0
    raw = zlib.decompress(bytes(idat))
    bpp = 3 if color_type == 2 else 4
    stride = width * bpp
    out = bytearray(height * stride)
    prev = bytearray(stride)
    idx = 0
    for y in range(height):
        filt = raw[idx]
        idx += 1
        row = bytearray(raw[idx:idx + stride])
        idx += stride
        if filt == 1:
            for i in range(bpp, stride):
                row[i] = (row[i] + row[i - bpp]) & 255
        elif filt == 2:
            for i in range(stride):
                row[i] = (row[i] + prev[i]) & 255
        elif filt == 3:
            for i in range(stride):
                a = row[i - bpp] if i >= bpp else 0
                row[i] = (row[i] + ((a + prev[i]) >> 1)) & 255
        elif filt == 4:
            for i in range(stride):
                a = row[i - bpp] if i >= bpp else 0
                b = prev[i]
                c = prev[i - bpp] if i >= bpp else 0
                p = a + b - c
                pa, pb, pc = abs(p - a), abs(p - b), abs(p - c)
                pr = a if (pa <= pb and pa <= pc) else (b if pb <= pc else c)
                row[i] = (row[i] + pr) & 255
        out[y * stride:(y + 1) * stride] = row
        prev = row
    if bpp == 3:
        return out, width, height
    rgb = bytearray(width * height * 3)
    rgb[0::3] = out[0::4]
    rgb[1::3] = out[1::4]
    rgb[2::3] = out[2::4]
    return rgb, width, height


def _encode_png_b64(rgb, w, h):
    """Encode RGB bytes to base64 PNG string for tk.PhotoImage(data=...)."""
    def chunk(ctype, payload):
        return (struct.pack(">I", len(payload)) + ctype + payload +
                struct.pack(">I", zlib.crc32(ctype + payload) & 0xFFFFFFFF))

    raw = bytearray()
    stride = w * 3
    for y in range(h):
        raw.append(0)
        raw.extend(rgb[y * stride:(y + 1) * stride])
    png = (b"\x89PNG\r\n\x1a\n"
           + chunk(b"IHDR", struct.pack(">IIBBBBB", w, h, 8, 2, 0, 0, 0))
           + chunk(b"IDAT", zlib.compress(bytes(raw), 6))
           + chunk(b"IEND", b""))
    return base64.b64encode(png)


def _smooth_resize_rgb(src, sw, sh, dw, dh):
    """Exact-size bilinear resize + light 3x3 blur in pure Python (no zoom pixel blocks)."""
    x_idx = []
    x_w = []
    for x in range(dw):
        gx = (x + 0.5) * sw / dw - 0.5
        x0 = max(0, min(sw - 1, int(gx)))
        x1 = max(0, min(sw - 1, x0 + 1))
        t = max(0.0, min(1.0, gx - x0))
        x_idx.append((x0 * 3, x1 * 3))
        x_w.append(t)
    out = bytearray(dw * dh * 3)
    for y in range(dh):
        gy = (y + 0.5) * sh / dh - 0.5
        y0 = max(0, min(sh - 1, int(gy)))
        y1 = max(0, min(sh - 1, y0 + 1))
        ty = max(0.0, min(1.0, gy - y0))
        row0 = y0 * sw * 3
        row1 = y1 * sw * 3
        drow = y * dw * 3
        for x in range(dw):
            (x0, x1), tx = x_idx[x], x_w[x]
            for c in range(3):
                a = src[row0 + x0 + c] * (1 - tx) + src[row0 + x1 + c] * tx
                b = src[row1 + x0 + c] * (1 - tx) + src[row1 + x1 + c] * tx
                out[drow + x * 3 + c] = int(a * (1 - ty) + b * ty + 0.5)

    # Blend soft navy veil + 3x3 blur to remove harsh sharpness
    vr, vg, vb = 11, 31, 58
    blurred = bytearray(len(out))
    for y in range(dh):
        ym = max(0, y - 1) * dw * 3
        yp = min(dh - 1, y + 1) * dw * 3
        yc = y * dw * 3
        for x in range(dw):
            xm = max(0, x - 1) * 3
            xp = min(dw - 1, x + 1) * 3
            xc = x * 3
            r = (out[ym + xm] + out[ym + xc] + out[ym + xp] +
                 out[yc + xm] + out[yc + xc] + out[yc + xp] +
                 out[yp + xm] + out[yp + xc] + out[yp + xp]) // 9
            g = (out[ym + xm + 1] + out[ym + xc + 1] + out[ym + xp + 1] +
                 out[yc + xm + 1] + out[yc + xc + 1] + out[yc + xp + 1] +
                 out[yp + xm + 1] + out[yp + xc + 1] + out[yp + xp + 1]) // 9
            b = (out[ym + xm + 2] + out[ym + xc + 2] + out[ym + xp + 2] +
                 out[yc + xm + 2] + out[yc + xc + 2] + out[yc + xp + 2] +
                 out[yp + xm + 2] + out[yp + xc + 2] + out[yp + xp + 2]) // 9
            blurred[yc + xc] = int(r * 0.78 + vr * 0.22)
            blurred[yc + xc + 1] = int(g * 0.78 + vg * 0.22)
            blurred[yc + xc + 2] = int(b * 0.78 + vb * 0.22)
    return blurred


def _smooth_png_photo(path, w, h):
    """Create a smooth anti-aliased tk.PhotoImage at exact w x h without Pillow."""
    rgb, sw, sh = _decode_png_rgb(path)
    if rgb is None:
        return None
    smooth = _smooth_resize_rgb(rgb, sw, sh, w, h)
    return tk.PhotoImage(data=_encode_png_b64(smooth, w, h))


# ============================ GUI HELPERS ============================
class ScrollFrame(tk.Frame):
    """A frame that scrolls vertically. Put page content in .inner."""

    def __init__(self, master):
        super().__init__(master, bg=BG)
        self.canvas = tk.Canvas(self, bg=BG, highlightthickness=0, bd=0)
        bar = ttk.Scrollbar(self, orient="vertical", command=self.canvas.yview)
        self.inner = ttk.Frame(self.canvas, padding=(32, 28))
        self.inner.bind("<Configure>",
                        lambda e: self.canvas.configure(scrollregion=self.canvas.bbox("all")))
        window = self.canvas.create_window((0, 0), window=self.inner, anchor="nw")
        self.canvas.bind("<Configure>", lambda e: self.canvas.itemconfigure(window, width=e.width))
        self.canvas.configure(yscrollcommand=bar.set)
        bar.pack(side="right", fill="y")
        self.canvas.pack(side="left", fill="both", expand=True)


# ============================ GUI ============================
class HotelApp(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title(f"{HOTEL_NAME} | Reservations")
        self.geometry("1920x1080")
        self.minsize(1280, 720)
        self.configure(bg=NAVY)
        self.user = None
        self.role = None
        self.photo_refs = {}   # keeps card images from being garbage-collected
        self.current_tab = 0
        self._syncing_search = False

        # Login background state
        self._login_bg_active = False
        self._login_bg_photo = None
        self._login_bg_size = None
        self._login_bg_job = None
        self._login_bg_cache = {}

        self._setup_style()
        self.bind_all("<MouseWheel>", self._on_wheel)
        self.bind_all("<Button-4>", self._on_wheel)
        self.bind_all("<Button-5>", self._on_wheel)
        self.show_login()

    # ---------- styling & helpers ----------
    def _setup_style(self):
        s = ttk.Style(self)
        s.theme_use("clam")
        s.configure("TFrame", background=BG)
        s.configure("Card.TFrame", background=CARD)
        s.configure("Chosen.TFrame", background=CHOSEN)
        s.configure("TLabel", background=BG, foreground=TEXT, font=F_BODY)
        s.configure("Card.TLabel", background=CARD, foreground=TEXT, font=F_BODY)
        s.configure("Chosen.TLabel", background=CHOSEN, foreground=NAVY, font=F_BODY)
        s.configure("Muted.TLabel", background=CARD, foreground=MUTED, font=F_SMALL)
        s.configure("ChosenMuted.TLabel", background=CHOSEN, foreground=MUTED, font=F_SMALL)
        s.configure("Field.TLabel", background=CARD, foreground=MUTED, font=("Segoe UI", 8, "bold"))
        s.configure("Heading.TLabel", background=CARD, foreground=NAVY, font=("Segoe UI", 13, "bold"))
        s.configure("ChosenHeading.TLabel", background=CHOSEN, foreground=NAVY, font=("Segoe UI", 13, "bold"))
        s.configure("CardTitle.TLabel", background=CARD, foreground=NAVY, font=("Segoe UI", 12, "bold"))
        s.configure("Section.TLabel", background=BG, foreground=NAVY, font=("Segoe UI", 12, "bold"))
        s.configure("Title.TLabel", background=BG, foreground=NAVY, font=("Segoe UI", 20, "bold"))
        s.configure("Step.TLabel", background=BG, foreground=MUTED, font=("Segoe UI", 8, "bold"))
        s.configure("Gold.TButton", background=GOLD, foreground=NAVY,
                    font=("Segoe UI", 10, "bold"), padding=(16, 9), borderwidth=0)
        s.map("Gold.TButton", background=[("active", GOLD_HOVER)])
        s.configure("LoginGold.TButton", background=GOLD, foreground=NAVY,
                    font=("Segoe UI", 11, "bold"), padding=(20, 11), borderwidth=0)
        s.map("LoginGold.TButton", background=[("active", GOLD_HOVER)])
        s.configure("Navy.TButton", background=NAVY, foreground="white",
                    font=("Segoe UI", 10, "bold"), padding=(16, 9), borderwidth=0)
        s.map("Navy.TButton", background=[("active", NAVY_HOVER)])
        s.configure("LoginNavy.TButton", background=NAVY, foreground="white",
                    font=("Segoe UI", 11, "bold"), padding=(20, 11), borderwidth=0)
        s.map("LoginNavy.TButton", background=[("active", NAVY_HOVER)])
        s.configure("Ghost.TButton", background=LINE, foreground=NAVY,
                    font=("Segoe UI", 10, "bold"), padding=(12, 8), borderwidth=0)
        s.map("Ghost.TButton", background=[("active", "#D1D5DB")])
        s.configure("Danger.TButton", background="#FDE2E2", foreground=DANGER,
                    font=("Segoe UI", 10, "bold"), padding=(12, 8), borderwidth=0)
        s.map("Danger.TButton", background=[("active", "#FBCACA")])
        s.configure("Treeview", rowheight=30, font=F_BODY)
        s.configure("Treeview.Heading", font=("Segoe UI", 10, "bold"))

    def clear(self):
        if self._login_bg_job is not None:
            try:
                self.after_cancel(self._login_bg_job)
            except Exception:
                pass
            self._login_bg_job = None
        for widget in self.winfo_children():
            widget.destroy()

    def _on_wheel(self, event):
        """Scroll the page under the mouse pointer."""
        if event.num == 4:
            step = -1
        elif event.num == 5:
            step = 1
        else:
            step = -1 if event.delta > 0 else 1
        try:
            widget = self.winfo_containing(event.x_root, event.y_root)
        except (KeyError, tk.TclError):
            return
        while widget is not None and not isinstance(widget, ScrollFrame):
            widget = widget.master
        if widget is not None:
            widget.canvas.yview_scroll(step, "units")

    def _find_photo_path(self, key):
        for filename in photo_variants(key):
            candidate = os.path.join(PHOTO_DIR, filename)
            if os.path.exists(candidate):
                return candidate
        return None

    def _load_photo(self, key):
        """Load and scale a card photo to the exact PHOTO_WIDTH x PHOTO_HEIGHT size."""
        path = self._find_photo_path(key)
        if path is None:
            return None

        cache_key = key.strip().lower()
        if cache_key in self.photo_refs:
            return self.photo_refs[cache_key]

        if PIL_OK:
            img = Image.open(path).convert("RGBA")
            w, h = img.size
            target_ratio = PHOTO_WIDTH / PHOTO_HEIGHT
            ratio = w / h
            if ratio > target_ratio:
                new_w = int(h * target_ratio)
                left = (w - new_w) // 2
                img = img.crop((left, 0, left + new_w, h))
            else:
                new_h = int(w / target_ratio)
                top = (h - new_h) // 2
                img = img.crop((0, top, w, top + new_h))
            img = img.resize((PHOTO_WIDTH, PHOTO_HEIGHT), _LANCZOS)
            photo = ImageTk.PhotoImage(img)
        else:
            image = tk.PhotoImage(file=path)
            iw, ih = image.width(), image.height()
            if iw > 0 and ih > 0:
                scale = max(PHOTO_WIDTH / iw, PHOTO_HEIGHT / ih)
                if scale > 1:
                    z = int(round(scale))
                    if z > 1:
                        image = image.zoom(z, z)
                elif scale < 1:
                    s_val = max(1, int(math.floor(1 / scale)))
                    if s_val > 1:
                        image = image.subsample(s_val, s_val)
            photo = image

        self.photo_refs[cache_key] = photo
        return photo

    def _photo_box(self, parent, key, bg=LINE):
        """Fixed-size 280x180 photo box so every room/facility card aligns identically."""
        box = tk.Canvas(parent, width=PHOTO_WIDTH, height=PHOTO_HEIGHT,
                        bg=bg, highlightthickness=0, bd=0)
        photo = self._load_photo(key)
        if photo:
            box.create_image(PHOTO_WIDTH // 2, PHOTO_HEIGHT // 2,
                             image=photo, anchor="center")
        else:
            label = key.replace("_", " ")
            box.create_text(PHOTO_WIDTH // 2, PHOTO_HEIGHT // 2,
                            text=f"Add photo\n{PHOTO_DIR}/{label}.png",
                            fill=MUTED, font=F_SMALL, justify="center")
        return box

    def _card(self, parent, title=None, pad=22):
        card = ttk.Frame(parent, style="Card.TFrame", padding=pad)
        card.pack(fill="x", pady=(0, 18))
        if title:
            ttk.Label(card, text=title, style="CardTitle.TLabel").pack(anchor="w", pady=(0, 8))
        return card

    # ---------- login / guest registration ----------
    def _on_login_canvas_configure(self, event):
        if getattr(self, "_login_bg_active", False):
            self._schedule_login_bg()

    def _schedule_login_bg(self):
        if self._login_bg_job is not None:
            try:
                self.after_cancel(self._login_bg_job)
            except Exception:
                pass
        self._login_bg_job = self.after(220, lambda: self._resize_login_bg())

    def _resize_login_bg(self, w=None, h=None):
        self._login_bg_job = None
        if not getattr(self, "_login_bg_active", False):
            return
        canvas = getattr(self, "login_bg_canvas", None)
        if canvas is None or not canvas.winfo_exists():
            return

        if not w or not h or w <= 1 or h <= 1:
            w, h = canvas.winfo_width(), canvas.winfo_height()
        if w <= 1 or h <= 1:
            w, h = self.winfo_width(), self.winfo_height()
        if w <= 1 or h <= 1:
            w, h = 1280, 720

        if self._login_bg_size == (w, h) and self._login_bg_photo is not None:
            return
        self._login_bg_size = (w, h)

        path = self._find_photo_path(LOGIN_BG_KEY)
        canvas.delete("all")
        if not path:
            self._login_bg_photo = None
            return

        cache_key = (path, w, h)
        if cache_key in self._login_bg_cache:
            photo = self._login_bg_cache[cache_key]
            self._login_bg_photo = photo
            canvas.create_image(w // 2, h // 2, image=photo, anchor="center")
            return

        if PIL_OK:
            img = Image.open(path).convert("RGB")
            iw, ih = img.size

            # Full-screen blurred & darkened cover backdrop
            cover_scale = max(w / iw, h / ih)
            cw = max(w, int(round(iw * cover_scale)))
            ch = max(h, int(round(ih * cover_scale)))
            bg_img = img.resize((cw, ch), _RESAMPLE)
            left = (cw - w) // 2
            top = (ch - h) // 2
            bg_img = bg_img.crop((left, top, left + w, top + h))
            bg_img = bg_img.filter(ImageFilter.GaussianBlur(18))
            bg_img = ImageEnhance.Brightness(bg_img).enhance(0.36)

            # Fit whole hotel sign in screen (no clipping), softened
            fit_scale = min(w / iw, h / ih)
            fw = max(1, int(round(iw * fit_scale)))
            fh = max(1, int(round(ih * fit_scale)))
            fg_img = img.resize((fw, fh), _RESAMPLE)
            if fit_scale > 1.4:
                fg_img = fg_img.filter(ImageFilter.GaussianBlur(1.0))
            fg_img = ImageEnhance.Contrast(fg_img).enhance(0.93)

            # Feather edges smoothly onto backdrop
            mask = Image.new("L", (fw, fh), 255)
            mask = mask.filter(ImageFilter.GaussianBlur(28))
            fg_rgba = fg_img.convert("RGBA")
            fg_rgba.putalpha(mask)
            base_rgba = bg_img.convert("RGBA")
            base_rgba.paste(fg_rgba, ((w - fw) // 2, (h - fh) // 2), fg_rgba)
            comp = base_rgba.convert("RGB")

            # Soft navy veil to reduce harsh contrast/sharpness
            veil = Image.new("RGB", (w, h), (11, 31, 58))
            comp = Image.blend(comp, veil, 0.22)
            photo = ImageTk.PhotoImage(comp)
        else:
            # Pure-Tk fallback using exact-size smooth resizer (no zoom blocks)
            photo = _smooth_png_photo(path, w, h)
            if photo is None:
                try:
                    raw = tk.PhotoImage(file=path)
                    iw, ih = raw.width(), raw.height()
                    scale = max(w / iw, h / ih)
                    z = max(1, int(round(scale)))
                    if z > 1:
                        raw = raw.zoom(z, z)
                    photo = raw
                except Exception:
                    photo = None

        self._login_bg_photo = photo
        if photo is not None:
            self._login_bg_cache[cache_key] = photo
            canvas.create_image(w // 2, h // 2, image=photo, anchor="center")

    def _setup_login_shell(self):
        """Create full-page Canvas background + larger centered login card."""
        self._login_bg_active = True
        self._login_bg_size = None
        self._login_bg_photo = None
        self.configure(bg="#0F1722")

        self.login_bg_canvas = tk.Canvas(self, bg="#0F1722", highlightthickness=0, bd=0)
        self.login_bg_canvas.pack(fill="both", expand=True)
        self.login_bg_canvas.bind("<Configure>", self._on_login_canvas_configure)

        card = tk.Frame(self, bg=CARD, padx=64, pady=48,
                        highlightbackground=LINE, highlightthickness=1)
        card.place(relx=0.5, rely=0.5, anchor="center")
        card.lift()

        self.after(50, lambda: self._resize_login_bg())
        self.after(300, lambda: self._resize_login_bg())
        return card

    def show_login(self, prefill_username=None):
        self.clear()
        self.user = self.role = None
        card = self._setup_login_shell()

        tk.Label(card, text=HOTEL_NAME, bg=CARD, fg=NAVY, font=("Segoe UI", 26, "bold")).pack()
        tk.Label(card, text=f"{HOTEL_CITY} · Reservation System", bg=CARD, fg=MUTED,
                 font=("Segoe UI", 10)).pack(pady=(4, 24))
        self.username_entry = self._login_field(card, "Name / Username")
        if prefill_username:
            self.username_entry.insert(0, prefill_username)
        self.password_entry = self._login_field(card, "Password", show="*")
        self.password_entry.bind("<Return>", lambda e: self.login())
        ttk.Button(card, text="Sign in", style="LoginGold.TButton", command=self.login).pack(
            fill="x", pady=(20, 10))
        ttk.Button(card, text="Register new account", style="LoginNavy.TButton",
                   command=self.show_register).pack(fill="x", pady=(0, 12))
        tk.Label(card, text="Demo: guest / guest123  ·  admin / admin123", bg=CARD, fg=MUTED,
                 font=("Segoe UI", 9)).pack()

    def show_register(self):
        self.clear()
        card = self._setup_login_shell()
        tk.Label(card, text=HOTEL_NAME, bg=CARD, fg=NAVY, font=("Segoe UI", 24, "bold")).pack()
        tk.Label(card, text="Register Page", bg=CARD, fg=MUTED,
                 font=("Segoe UI", 10)).pack(pady=(4, 20))
        self.reg_name_entry = self._login_field(card, "Name / Username")
        self.reg_email_entry = self._login_field(card, "Gmail / Email")
        self.reg_password_entry = self._login_field(card, "Password", show="*")
        self.reg_confirm_entry = self._login_field(card, "Confirm password", show="*")
        self.reg_admin_var = tk.BooleanVar(value=False)
        tk.Checkbutton(card, text="Register for admin (Waiting Assign)", variable=self.reg_admin_var,
                       bg=CARD, fg=NAVY, activebackground=CARD, font=F_SMALL,
                       selectcolor=CARD).pack(anchor="w", pady=(10, 0))
        self.reg_confirm_entry.bind("<Return>", lambda e: self.register_clicked())
        ttk.Button(card, text="Register", style="LoginGold.TButton",
                   command=self.register_clicked).pack(fill="x", pady=(18, 10))
        ttk.Button(card, text="← Back to sign in", style="Ghost.TButton",
                   command=self.show_login).pack(fill="x")
        tk.Label(card, text="Guests go to Login Page. Admin registrations wait for Assign New Admin.",
                 bg=CARD, fg=MUTED, font=("Segoe UI", 8), wraplength=360,
                 justify="center").pack(pady=(12, 0))

    def register_clicked(self):
        name = self.reg_name_entry.get().strip()
        email = self.reg_email_entry.get().strip()
        password = self.reg_password_entry.get()
        confirm = self.reg_confirm_entry.get()
        want_admin = self.reg_admin_var.get()
        status, errors = register_account(DB["users"], DB["pending_admins"],
                                          name, email, password, confirm, want_admin)
        if errors:
            messagebox.showerror("Registration failed", "\n".join(errors))
            return
        if status == "waiting":
            messagebox.showinfo("Waiting Assign",
                                f"Admin request for '{name}' is Waiting Assign.\n"
                                "An existing admin will assign it in Admin → Assign New Admin.")
            self.show_login(prefill_username=name)
        else:
            messagebox.showinfo("Registration successful",
                                f"Guest account '{name}' created. You can sign in now.")
            self.show_login(prefill_username=name)

    def _login_field(self, parent, label, show=""):
        tk.Label(parent, text=label.upper(), bg=CARD, fg=MUTED,
                 font=("Segoe UI", 8, "bold")).pack(anchor="w", pady=(8, 0))
        entry = ttk.Entry(parent, width=36, show=show, font=("Segoe UI", 11))
        entry.pack(fill="x", ipady=6, pady=(4, 0))
        return entry

    def login(self):
        username = self.username_entry.get().strip()
        account = DB["users"].get(username)
        if account and account["password"] == self.password_entry.get():
            self.user, self.role = username, account["role"]
            self._login_bg_active = False
            self._login_bg_photo = None
            self.build_main()
        else:
            messagebox.showerror("Sign in failed", "Wrong username or password.")

    # ---------- main layout: top bar, toggleable sidebar, scrollable pages ----------
    def build_main(self):
        self._login_bg_active = False
        self.clear()
        self.configure(bg=BG)

        top = tk.Frame(self, bg=NAVY)
        top.pack(fill="x")
        tk.Button(top, text="☰", command=self.toggle_sidebar, bg=NAVY, fg="white",
                  activebackground=NAVY_HOVER, activeforeground="white", relief="flat", bd=0,
                  font=("Segoe UI", 15), cursor="hand2", padx=14).pack(side="left", padx=(16, 8), pady=12)
        tk.Label(top, text=HOTEL_NAME.upper(), bg=NAVY, fg=GOLD,
                 font=("Segoe UI", 15, "bold")).pack(side="left")
        tk.Button(top, text="Log out", command=self.show_login, bg=NAVY, fg="white",
                  activebackground=NAVY_HOVER, activeforeground="white", relief="flat", bd=0,
                  cursor="hand2", font=F_BODY).pack(side="right", padx=24)
        tk.Label(top, text=f"{self.user}  ·  {self.role}", bg=NAVY, fg="#C7CED9",
                 font=F_SMALL).pack(side="right", padx=8)

        body = tk.Frame(self, bg=BG)
        body.pack(fill="both", expand=True)
        self.sidebar = tk.Frame(body, bg=NAVY, width=240)
        self.sidebar.pack(side="left", fill="y")
        self.sidebar.pack_propagate(False)
        self.sidebar_open = True
        self.content = tk.Frame(body, bg=BG)
        self.content.pack(side="left", fill="both", expand=True)

        tk.Label(self.sidebar, text="MENU", bg=NAVY, fg="#8FA3BF",
                 font=("Segoe UI", 8, "bold")).pack(anchor="w", padx=28, pady=(26, 10))
        names = ["Dashboard", "Book a Room", "Bookings", "Reviews"]
        if self.role == "admin":
            names.append("Admin")
        self.pages, self.nav_items = [], []
        for i, name in enumerate(names):
            item = tk.Label(self.sidebar, text=name, anchor="w", bg=NAVY, fg="white",
                            font=("Segoe UI", 11), padx=22, pady=12, cursor="hand2")
            item.pack(fill="x", padx=14, pady=3)
            item.bind("<Button-1>", lambda e, idx=i: self.go_tab(idx))
            item.bind("<Enter>", lambda e, idx=i: self._nav_hover(idx, True))
            item.bind("<Leave>", lambda e, idx=i: self._nav_hover(idx, False))
            self.nav_items.append(item)
            self.pages.append(ScrollFrame(self.content))

        self.build_dashboard(self.pages[0].inner)
        self.build_booking(self.pages[1].inner)
        self.build_bookings(self.pages[2].inner)
        self.build_reviews(self.pages[3].inner)
        if self.role == "admin":
            self.build_admin(self.pages[4].inner)
        self.go_tab(0)

    def toggle_sidebar(self):
        if self.sidebar_open:
            self.sidebar.pack_forget()
        else:
            self.sidebar.pack(side="left", fill="y", before=self.content)
        self.sidebar_open = not self.sidebar_open

    def go_tab(self, index):
        self.current_tab = index
        for i, page in enumerate(self.pages):
            if i == index:
                page.pack(fill="both", expand=True)
            else:
                page.pack_forget()
        for i, item in enumerate(self.nav_items):
            if i == index:
                item.config(bg=GOLD, fg=NAVY, font=("Segoe UI", 11, "bold"))
            else:
                item.config(bg=NAVY, fg="white", font=("Segoe UI", 11))

    def _nav_hover(self, index, on):
        if index != self.current_tab:
            self.nav_items[index].config(bg=NAVY_HOVER if on else NAVY)

    # ---------- dashboard (front page) ----------
    def build_dashboard(self, parent):
        hero = tk.Frame(parent, bg=NAVY, padx=48, pady=40)
        hero.pack(fill="x", pady=(0, 28))
        tk.Label(hero, text=f"Welcome to {HOTEL_NAME}", bg=NAVY, fg="white",
                 font=("Segoe UI", 30, "bold")).pack(anchor="w")
        tk.Label(hero, text="Experience Comfort, Elegance, and Exceptional Hospitality.",
                 bg=NAVY, fg=GOLD, font=("Segoe UI", 14, "bold")).pack(anchor="w", pady=(6, 20))
        for text in WELCOME_PARAGRAPHS:
            tk.Label(hero, text=text, bg=NAVY, fg="#D7DCE5", font=("Segoe UI", 11),
                     wraplength=1100, justify="left").pack(anchor="w", pady=(0, 10))
        tk.Button(hero, text="Book a room", command=lambda: self.go_tab(1), bg=GOLD, fg=NAVY,
                  activebackground=GOLD_HOVER, relief="flat", bd=0, cursor="hand2",
                  font=("Segoe UI", 11, "bold"), padx=24, pady=10).pack(anchor="w", pady=(14, 0))

        # Featured rooms (all 4 room types in a wrap-safe 3-column grid)
        ttk.Label(parent, text="Featured rooms", style="Section.TLabel").pack(anchor="w")
        row = ttk.Frame(parent)
        row.pack(fill="x", pady=(10, 28))
        for idx, room in enumerate(FEATURED):
            self._room_card(row, room).grid(
                row=idx // 3, column=idx % 3, padx=(0, 24), pady=(0, 20), sticky="nw")

        # Featured facilities (Pool, Gym, Mini bar, Rooftop lounge, RapidKL airport)
        ttk.Label(parent, text="Featured facilities", style="Section.TLabel").pack(anchor="w")
        fac_row = ttk.Frame(parent)
        fac_row.pack(fill="x", pady=(10, 28))
        for idx, (title, photo_key, blurb) in enumerate(FACILITY_HIGHLIGHTS):
            self._facility_card(fac_row, title, photo_key, blurb).grid(
                row=idx // 3, column=idx % 3, padx=(0, 24), pady=(0, 20), sticky="nw")

        # Bullet lists
        info = ttk.Frame(parent)
        info.pack(fill="x")
        self._bullet_card(info, "Facilities", FACILITIES).pack(side="left", padx=(0, 24), anchor="n")
        self._bullet_card(info, "Room amenities", AMENITIES).pack(side="left", anchor="n")

    def _room_card(self, parent, room):
        card = ttk.Frame(parent, style="Card.TFrame", padding=18)
        self._photo_box(card, room).pack(anchor="w")
        ttk.Label(card, text=room, style="Heading.TLabel").pack(anchor="w", pady=(14, 0))
        ttk.Label(card, text=f"RM {ROOM_RATE[room]} / night  ·  up to {ROOM_MAX_GUESTS[room]} guests",
                  style="Muted.TLabel").pack(anchor="w", pady=(2, 0))
        ttk.Label(card, text=ROOM_BLURB[room], style="Card.TLabel",
                  wraplength=340).pack(anchor="w", pady=(6, 14))
        ttk.Button(card, text="Book this room", style="Gold.TButton",
                   command=lambda r=room: self.open_booking(r)).pack(anchor="w")
        return card

    def _facility_card(self, parent, title, photo_key, blurb):
        card = ttk.Frame(parent, style="Card.TFrame", padding=18)
        self._photo_box(card, photo_key).pack(anchor="w")
        ttk.Label(card, text=title, style="Heading.TLabel").pack(anchor="w", pady=(14, 0))
        ttk.Label(card, text=blurb, style="Card.TLabel",
                  wraplength=340).pack(anchor="w", pady=(6, 14))
        return card

    def _bullet_card(self, parent, title, items):
        card = ttk.Frame(parent, style="Card.TFrame", padding=22)
        ttk.Label(card, text=title, style="CardTitle.TLabel").pack(anchor="w", pady=(0, 8))
        for item in items:
            ttk.Label(card, text=f"•  {item}", style="Card.TLabel").pack(anchor="w", pady=2)
        return card

    def open_booking(self, room):
        self.go_tab(1)
        today = date.today()
        s = self.search
        if s["adults"] + s["children"] > ROOM_MAX_GUESTS[room]:
            s = {**s, "adults": min(2, ROOM_MAX_GUESTS[room]), "children": 0}
        if s["ci"] < today or s["co"] <= s["ci"]:
            s = {**s, "ci": today + timedelta(days=1), "co": today + timedelta(days=3)}
        self.search = s
        self._syncing_search = True
        try:
            self.adults_var.set(str(s["adults"]))
            self.children_var.set(str(s["children"]))
            self.ci_var.set(s["ci"].strftime(DATE_FMT))
            self.co_var.set(s["co"].strftime(DATE_FMT))
        finally:
            self._syncing_search = False
        self.selected_room = None
        self.show_search()
        self.select_room(room)

    # ---------- booking: search -> guest details -> payment -> receipt ----------
    def build_booking(self, parent):
        today = date.today()
        self.search = {"adults": 2, "children": 0,
                       "ci": today + timedelta(days=1), "co": today + timedelta(days=3)}
        self.selected_room = None
        self.package_choice = "Breakfast"
        self.offer_choice = "No offer"
        self.guest_vars = None  # created lazily in show_checkout, survives Back
        self.adults_var = tk.StringVar(value="2")
        self.children_var = tk.StringVar(value="0")
        self.ci_var = tk.StringVar(value=self.search["ci"].strftime(DATE_FMT))
        self.co_var = tk.StringVar(value=self.search["co"].strftime(DATE_FMT))
        self.search_error_var = tk.StringVar(value="")

        # Auto-update the UI when the user changes search inputs
        self.adults_var.trace_add("write", lambda *a: self.search_rooms(silent=True))
        self.children_var.trace_add("write", lambda *a: self.search_rooms(silent=True))
        self.ci_var.trace_add("write", lambda *a: self.search_rooms(silent=True))
        self.co_var.trace_add("write", lambda *a: self.search_rooms(silent=True))

        self.booking_host = tk.Frame(parent, bg=BG)
        self.booking_host.pack(fill="both", expand=True)
        self.show_search()

    def _clear_host(self):
        for widget in self.booking_host.winfo_children():
            widget.destroy()

    def _field(self, parent, label, var, show="", width=30, inline=False):
        box = ttk.Frame(parent, style="Card.TFrame")
        if inline:
            box.pack(side="left", padx=(0, 18), pady=6)
        else:
            box.pack(fill="x", pady=6)
        ttk.Label(box, text=label.upper(), style="Field.TLabel").pack(anchor="w")
        entry = ttk.Entry(box, textvariable=var, show=show, width=width, font=F_BODY)
        entry.pack(fill="x" if not inline else None, ipady=5, pady=(4, 0))
        return entry

    def _combo(self, parent, label, values, var, command):
        box = ttk.Frame(parent, style="Card.TFrame")
        box.pack(fill="x", pady=6)
        ttk.Label(box, text=label.upper(), style="Field.TLabel").pack(anchor="w")
        combo = ttk.Combobox(box, values=values, textvariable=var, state="readonly", font=F_BODY)
        combo.pack(fill="x", ipady=5, pady=(4, 0))
        combo.bind("<<ComboboxSelected>>", lambda e: command())

    def _step_header(self, step, title, back):
        top = ttk.Frame(self.booking_host)
        top.pack(fill="x", pady=(0, 18))
        ttk.Button(top, text="← Back", style="Ghost.TButton", command=back).pack(side="left")
        text = ttk.Frame(top)
        text.pack(side="left", padx=20)
        ttk.Label(text, text=f"STEP {step} OF 3", style="Step.TLabel").pack(anchor="w")
        ttk.Label(text, text=title, style="Title.TLabel").pack(anchor="w")

    def _stay_summary(self, parent):
        s = self.search
        nights = nights_between(s["ci"], s["co"])
        ttk.Label(parent, text="Your stay", style="CardTitle.TLabel").pack(anchor="w")
        ttk.Label(parent, text=self.selected_room, style="Heading.TLabel").pack(anchor="w", pady=(10, 0))
        ttk.Label(parent, text=f"{s['ci']:%d %b} – {s['co']:%d %b %Y}",
                  style="Muted.TLabel").pack(anchor="w", pady=(4, 0))
        ttk.Label(parent, text=f"{nights} night(s)  ·  {s['adults']} adult(s), {s['children']} child(ren)",
                  style="Muted.TLabel").pack(anchor="w", pady=(0, 12))

    def _price_row(self, parent, label, amount, strong=False):
        style = "Heading.TLabel" if strong else "Card.TLabel"
        row = ttk.Frame(parent, style="Card.TFrame")
        row.pack(fill="x", pady=3)
        ttk.Label(row, text=label, style=style).pack(side="left")
        ttk.Label(row, text=amount, style=style).pack(side="right")

    def draw_prices(self, box):
        for widget in box.winfo_children():
            widget.destroy()
        s = self.search
        nights = nights_between(s["ci"], s["co"])
        q = price_quote(self.selected_room, nights, s["adults"], s["children"],
                        self.package_choice, self.offer_choice)
        self._price_row(box, "Room", f"RM {q['room']:,.2f}")
        self._price_row(box, "Package", f"RM {q['package']:,.2f}")
        if q["discount"]:
            self._price_row(box, "Discount", f"-RM {q['discount']:,.2f}")
        self._price_row(box, "Total", f"RM {q['total']:,.2f}", strong=True)

    # ----- step 1: search and choose a room -----
    def show_search(self):
        self._clear_host()
        bar = ttk.Frame(self.booking_host, style="Card.TFrame", padding=(22, 18))
        bar.pack(fill="x", pady=(0, 20))
        fields = [
            ("ADULTS", ttk.Spinbox(bar, from_=1, to=5, width=10, textvariable=self.adults_var)),
            ("CHILDREN", ttk.Spinbox(bar, from_=0, to=4, width=10, textvariable=self.children_var)),
            ("CHECK-IN  (YYYY-MM-DD)", ttk.Entry(bar, width=18, textvariable=self.ci_var)),
            ("CHECK-OUT  (YYYY-MM-DD)", ttk.Entry(bar, width=18, textvariable=self.co_var)),
        ]
        for col, (label, widget) in enumerate(fields):
            ttk.Label(bar, text=label, style="Field.TLabel").grid(
                row=0, column=col, sticky="w", padx=(0, 18))
            widget.grid(row=1, column=col, sticky="w", padx=(0, 18), pady=(4, 0), ipady=3)
        bar.columnconfigure(4, weight=1)
        ttk.Button(bar, text="Search rooms", style="Gold.TButton",
                   command=lambda: self.search_rooms(normalize=True)).grid(
            row=1, column=4, sticky="e", pady=(4, 0))

        # Inline validation message under the search bar
        tk.Label(self.booking_host, textvariable=self.search_error_var, bg=BG, fg=DANGER,
                 font=("Segoe UI", 9, "bold"), anchor="w").pack(fill="x", pady=(0, 8))

        # Normalize dates when leaving the fields or pressing Enter
        for widget in (fields[2][1], fields[3][1]):
            widget.bind("<FocusOut>", lambda e: self._normalize_date_fields())
            widget.bind("<Return>", lambda e: self.search_rooms(normalize=True))

        body = ttk.Frame(self.booking_host)
        body.pack(fill="both", expand=True)
        self.results = ttk.Frame(body)
        self.results.pack(side="left", fill="both", expand=True, anchor="n")
        self.summary = ttk.Frame(body, style="Card.TFrame", padding=24)
        self.summary.pack(side="left", fill="y", padx=(20, 0), anchor="n")
        self.refresh_results()
        self.refresh_summary()

    def _normalize_date_fields(self):
        """Rewrite valid YYYY-M-D inputs to canonical YYYY-MM-DD."""
        self._syncing_search = True
        try:
            ci = parse_ui_date(self.ci_var.get())
            co = parse_ui_date(self.co_var.get())
            if ci:
                self.ci_var.set(ci.strftime(DATE_FMT))
            if co:
                self.co_var.set(co.strftime(DATE_FMT))
        finally:
            self._syncing_search = False
        self.search_rooms(silent=True)

    def search_rooms(self, silent=False, normalize=False):
        if getattr(self, "_syncing_search", False):
            return
        if not hasattr(self, "results") or not self.results.winfo_exists():
            return

        adults_text = self.adults_var.get().strip()
        children_text = self.children_var.get().strip()
        ci_text = self.ci_var.get().strip()
        co_text = self.co_var.get().strip()

        errors = []
        adults = children = None
        if not adults_text.isdigit() or int(adults_text) < 1:
            errors.append("Adults must be at least 1.")
        else:
            adults = int(adults_text)
        if not children_text.isdigit() or int(children_text) < 0:
            errors.append("Children cannot be negative.")
        else:
            children = int(children_text)

        ci = parse_ui_date(ci_text)
        co = parse_ui_date(co_text)
        if ci is None:
            errors.append(f"Invalid check-in date '{ci_text}'. Use YYYY-MM-DD (4-digit year).")
        if co is None:
            errors.append(f"Invalid check-out date '{co_text}'. Use YYYY-MM-DD (4-digit year).")
        if ci and co:
            if ci < date.today():
                errors.append("Check-in date cannot be in the past.")
            if co <= ci:
                errors.append("Check-out must be after check-in.")

        if errors:
            self.search_error_var.set("⚠ " + " ".join(errors))
            if not silent:
                messagebox.showerror("Search", "\n".join(errors))
            return

        # Valid inputs: normalize text if requested (or always when button/enter used)
        if normalize:
            self._syncing_search = True
            try:
                self.ci_var.set(ci.strftime(DATE_FMT))
                self.co_var.set(co.strftime(DATE_FMT))
            finally:
                self._syncing_search = False

        self.search_error_var.set("")
        self.search = {"adults": adults, "children": children, "ci": ci, "co": co}

        # If the currently selected room is no longer valid for these new inputs, deselect it
        if self.selected_room:
            if ROOM_MAX_GUESTS[self.selected_room] < (adults + children):
                self.selected_room = None
            elif rooms_left(DB["bookings"], self.selected_room, ci, co) <= 0:
                self.selected_room = None

        self.refresh_results()
        self.refresh_summary()

    def refresh_results(self):
        if not hasattr(self, "results") or not self.results.winfo_exists():
            return
        for widget in self.results.winfo_children():
            widget.destroy()
        s = self.search
        guests = s["adults"] + s["children"]
        nights = nights_between(s["ci"], s["co"])
        ttk.Label(self.results, style="Section.TLabel",
                  text=f"{nights} night(s)  ·  {guests} guest(s)  ·  "
                       f"{s['ci']:%d %b %Y} – {s['co']:%d %b %Y}").pack(anchor="w", pady=(0, 14))

        shown = 0
        for room in ROOM_TYPES:
            if ROOM_MAX_GUESTS[room] < guests:
                continue
            left = rooms_left(DB["bookings"], room, s["ci"], s["co"])
            if left <= 0:
                continue
            shown += 1
            self._result_card(room, left, nights).pack(fill="x", pady=(0, 14))
        if shown == 0:
            ttk.Label(self.results, style="Section.TLabel",
                      text="No rooms are available for these dates and guest count.").pack(anchor="w")

    def _result_card(self, room, left, nights):
        s = self.search
        chosen = room == self.selected_room
        frame_style = "Chosen.TFrame" if chosen else "Card.TFrame"
        title_style = "ChosenHeading.TLabel" if chosen else "Heading.TLabel"
        text_style = "Chosen.TLabel" if chosen else "Card.TLabel"
        muted_style = "ChosenMuted.TLabel" if chosen else "Muted.TLabel"
        bg = CHOSEN if chosen else CARD

        card = ttk.Frame(self.results, style=frame_style, padding=18)
        self._photo_box(card, room, bg=bg).pack(side="left", padx=(0, 20))

        info = ttk.Frame(card, style=frame_style)
        info.pack(side="left", fill="x", expand=True)
        ttk.Label(info, text=room, style=title_style).pack(anchor="w")
        ttk.Label(info, text=f"Sleeps up to {ROOM_MAX_GUESTS[room]}  ·  {left} left for your dates",
                  style=muted_style).pack(anchor="w", pady=(2, 0))
        ttk.Label(info, text=ROOM_BLURB[room], style=text_style,
                  wraplength=360).pack(anchor="w", pady=(8, 0))

        side = ttk.Frame(card, style=frame_style)
        side.pack(side="right", anchor="n")
        total = price_quote(room, nights, s["adults"], s["children"], "Room Only", "No offer")["total"]
        ttk.Label(side, text=f"RM {ROOM_RATE[room]} / night", style=text_style).pack(anchor="e")
        ttk.Label(side, text=f"RM {total:,.0f} room only", style=muted_style).pack(anchor="e")
        ttk.Button(side, text="Selected ✓ (click to cancel)" if chosen else "Select",
                   style="Gold.TButton" if chosen else "Navy.TButton",
                   command=lambda r=room: self.select_room(r)).pack(anchor="e", pady=(12, 0))
        return card

    def select_room(self, room):
        # Clicking the already-selected room cancels/deselects it
        if self.selected_room == room:
            self.selected_room = None
            self.refresh_results()
            self.refresh_summary()
            return

        s = self.search
        guests = s["adults"] + s["children"]
        if ROOM_MAX_GUESTS[room] < guests:
            messagebox.showwarning(
                "Room", f"{room} sleeps at most {ROOM_MAX_GUESTS[room]} guests "
                        f"but you searched for {guests}.")
            return
        if rooms_left(DB["bookings"], room, s["ci"], s["co"]) <= 0:
            messagebox.showwarning("Room", f"No {room} rooms are free on those dates.")
            return
        self.selected_room = room
        self.refresh_results()
        self.refresh_summary()

    def refresh_summary(self):
        if not hasattr(self, "summary") or not self.summary.winfo_exists():
            return
        for widget in self.summary.winfo_children():
            widget.destroy()
        if not self.selected_room:
            ttk.Label(self.summary, text="Your stay", style="CardTitle.TLabel").pack(anchor="w")
            ttk.Label(self.summary, style="Muted.TLabel", wraplength=260,
                      text="Choose a room to see your stay here.").pack(anchor="w", pady=(10, 0))
            return
        self._stay_summary(self.summary)
        s = self.search
        nights = nights_between(s["ci"], s["co"])
        total = price_quote(self.selected_room, nights, s["adults"], s["children"],
                            "Room Only", "No offer")["total"]
        ttk.Label(self.summary, text=f"from RM {total:,.0f}", style="Card.TLabel").pack(anchor="w")
        ttk.Button(self.summary, text="Continue", style="Gold.TButton",
                   command=self.show_checkout).pack(fill="x", pady=(20, 0))

    # ----- step 2: guest details and extras -----
    def show_checkout(self):
        if not self.selected_room:
            return
        self._clear_host()
        if self.guest_vars is None:
            self.guest_vars = {"name": tk.StringVar(value=self.user),
                               "email": tk.StringVar(), "phone": tk.StringVar()}
        self.pkg_var = tk.StringVar(value=self.package_choice)
        self.offer_var = tk.StringVar(value=self.offer_choice)
        self._step_header(2, "Guest details", back=self.show_search)

        body = ttk.Frame(self.booking_host)
        body.pack(fill="both", expand=True)
        left = ttk.Frame(body)
        left.pack(side="left", fill="both", expand=True, anchor="n")
        right = ttk.Frame(body, style="Card.TFrame", padding=24)
        right.pack(side="left", fill="y", padx=(20, 0), anchor="n")

        guest = self._card(left, "Guest details")
        self._field(guest, "Full name", self.guest_vars["name"])
        self._field(guest, "Email", self.guest_vars["email"])
        self._field(guest, "Phone", self.guest_vars["phone"])

        extras = self._card(left, "Package & offer")
        self._combo(extras, "Package", list(PACKAGES), self.pkg_var, self.update_checkout_total)
        self._combo(extras, "Offer", list(OFFERS), self.offer_var, self.update_checkout_total)

        self._stay_summary(right)
        self.price_box = ttk.Frame(right, style="Card.TFrame")
        self.price_box.pack(fill="x")
        ttk.Button(right, text="Continue to payment", style="Gold.TButton",
                   command=self.continue_to_payment).pack(fill="x", pady=(20, 0))
        self.update_checkout_total()

    def update_checkout_total(self):
        self.package_choice = self.pkg_var.get()
        self.offer_choice = self.offer_var.get()
        self.draw_prices(self.price_box)

    def continue_to_payment(self):
        v = self.guest_vars
        errors = validate_contact(v["name"].get().strip(),
                                  v["email"].get().strip(), v["phone"].get().strip())
        if errors:
            messagebox.showerror("Please check", "\n".join(errors))
            return
        s = self.search
        form = {"name": v["name"].get().strip(),
                "adults": s["adults"], "children": s["children"],
                "room": self.selected_room, "check_in": s["ci"], "check_out": s["co"],
                "package": self.package_choice, "offer": self.offer_choice}
        errors = validate_booking(form, date.today())
        if errors:
            messagebox.showerror("Please check", "\n".join(errors))
            return
        self.show_payment()

    # ----- step 3: payment -----
    def show_payment(self):
        self._clear_host()
        self.card_vars = {"number": tk.StringVar(), "expiry": tk.StringVar(),
                          "cvv": tk.StringVar(),
                          "holder": tk.StringVar(value=self.guest_vars["name"].get().strip())}
        self._step_header(3, "Payment", back=self.show_checkout)

        body = ttk.Frame(self.booking_host)
        body.pack(fill="both", expand=True)
        left = ttk.Frame(body)
        left.pack(side="left", fill="both", expand=True, anchor="n")
        right = ttk.Frame(body, style="Card.TFrame", padding=24)
        right.pack(side="left", fill="y", padx=(20, 0), anchor="n")

        self.preview = tk.Canvas(left, width=400, height=236, bg=BG, highlightthickness=0)
        self.preview.pack(anchor="w", pady=(0, 18))

        form = self._card(left, "Card details")
        self.card_entries = {}
        self.card_entries["number"] = self._field(form, "Card number", self.card_vars["number"], width=40)
        row = ttk.Frame(form, style="Card.TFrame")
        row.pack(fill="x")
        self.card_entries["expiry"] = self._field(row, "Expiry (MM/YY)", self.card_vars["expiry"],
                                                  width=14, inline=True)
        self.card_entries["cvv"] = self._field(row, "CVV", self.card_vars["cvv"], show="*",
                                               width=8, inline=True)
        holder = self._field(form, "Name on card", self.card_vars["holder"])
        self.card_entries["holder"] = holder
        ttk.Label(form, style="Muted.TLabel", wraplength=520,
                  text="Demo only, nothing is charged. Test card: 4111 1111 1111 1111, "
                       "any future expiry, any 3-digit CVV.").pack(anchor="w", pady=(12, 0))

        self.card_entries["number"].bind("<KeyRelease>", lambda e: self._on_card_key("number"))
        self.card_entries["expiry"].bind("<KeyRelease>", lambda e: self._on_card_key("expiry"))
        self.card_entries["holder"].bind("<KeyRelease>", lambda e: self._on_card_key("holder"))

        self._stay_summary(right)
        self.pay_price_box = ttk.Frame(right, style="Card.TFrame")
        self.pay_price_box.pack(fill="x")
        self.draw_prices(self.pay_price_box)
        ttk.Button(right, text="Pay now", style="Gold.TButton",
                   command=self.pay_and_confirm).pack(fill="x", pady=(20, 0))
        self._draw_preview()

    def _format_entry(self, entry, var, limit, group):
        """Re-group digits as the user types, keeping the cursor where they are."""
        raw = var.get()
        caret = entry.index("insert")
        digits_before = sum(ch.isdigit() for ch in raw[:caret])
        digits = "".join(ch for ch in raw if ch.isdigit())[:limit]
        text = group(digits)
        if text == raw:
            return
        pos, seen = len(text), 0
        for i, ch in enumerate(text):
            if seen == digits_before:
                pos = i
                break
            if ch.isdigit():
                seen += 1
        entry.delete(0, "end")
        entry.insert(0, text)
        entry.icursor(pos)

    def _on_card_key(self, key):
        entry = self.card_entries[key]
        if key == "number":
            self._format_entry(entry, self.card_vars["number"], 16,
                               lambda d: " ".join(d[i:i + 4] for i in range(0, len(d), 4)))
        elif key == "expiry":
            self._format_entry(entry, self.card_vars["expiry"], 4,
                               lambda d: d if len(d) <= 2 else f"{d[:2]}/{d[2:]}")
        self._draw_preview()

    def _card_brand(self, digits):
        if digits.startswith("4"):
            return "VISA"
        if digits[:2] in ("51", "52", "53", "54", "55"):
            return "MASTERCARD"
        if digits[:2] in ("34", "37"):
            return "AMEX"
        return "CARD"

    def _draw_preview(self):
        c = self.preview
        c.delete("all")
        w, h = 400, 236
        c.create_rectangle(0, 0, w, h, fill=NAVY, outline="")
        c.create_oval(230, -70, 470, 170, fill=NAVY_HOVER, outline="")
        c.create_rectangle(28, 72, 78, 106, fill=GOLD, outline="")
        digits = "".join(ch for ch in self.card_vars["number"].get() if ch.isdigit())
        c.create_text(w - 28, 40, text=self._card_brand(digits), anchor="e",
                      fill=GOLD, font=("Segoe UI", 12, "bold"))
        number = self.card_vars["number"].get() or "•••• •••• •••• ••••"
        c.create_text(28, 146, text=number, anchor="w", fill="white", font=("Consolas", 18, "bold"))
        holder = self.card_vars["holder"].get().strip().upper() or "YOUR NAME"
        c.create_text(28, 200, text=holder, anchor="w", fill="#D7DCE5", font=("Segoe UI", 9, "bold"))
        expiry = self.card_vars["expiry"].get() or "MM/YY"
        c.create_text(w - 28, 200, text=f"VALID THRU  {expiry}", anchor="e",
                      fill="#D7DCE5", font=("Segoe UI", 9, "bold"))

    def pay_and_confirm(self):
        g = {k: var.get().strip() for k, var in self.guest_vars.items()}
        p = {k: var.get().strip() for k, var in self.card_vars.items()}
        errors = validate_contact(g["name"], g["email"], g["phone"])
        errors += validate_payment(p["number"], p["expiry"], p["cvv"], date.today())
        if not p["holder"]:
            errors.append("Name on card is required.")
        if errors:
            messagebox.showerror("Please check", "\n".join(errors))
            return

        s = self.search
        form = {"name": g["name"], "adults": s["adults"], "children": s["children"],
                "room": self.selected_room, "check_in": s["ci"], "check_out": s["co"],
                "package": self.package_choice, "offer": self.offer_choice}
        booking, errors = make_booking(DB["bookings"], form, self.user)
        if errors:
            messagebox.showerror("Booking not possible", "\n".join(errors))
            self.show_search()
            return

        # Demo only: keep the last 4 digits, never the full card number
        booking.update({"email": g["email"], "phone": g["phone"],
                        "paid": True, "card_last4": p["number"].replace(" ", "")[-4:]})
        self.selected_room = None
        self.guest_vars = None  # next stay starts with a blank guest form
        self.refresh_bookings()
        self.show_confirmation(booking)

    # ----- receipt -----
    def show_confirmation(self, booking):
        self._clear_host()
        card = self._card(self.booking_host, pad=40)
        bg, fg = STATUS_COLORS[booking["status"]]
        tk.Label(card, text="✓", bg=CARD, fg="#0F6B42", font=("Segoe UI", 40, "bold")).pack()
        ttk.Label(card, text="Pending Booking — Payment received", style="CardTitle.TLabel").pack(pady=(4, 0))
        ttk.Label(card, text=f"Reference {booking['reference']}", style="Muted.TLabel").pack(pady=(2, 18))

        rows = [
            ("Room", f"{booking['room']}  ·  Room {booking['room_no']}"),
            ("Guest", booking["name"]),
            ("Check-in", f"{booking['check_in']:%d %b %Y}"),
            ("Check-out", f"{booking['check_out']:%d %b %Y}  ({booking['nights']} night(s))"),
            ("Guests", f"{booking['adults']} adult(s), {booking['children']} child(ren)"),
            ("Package / offer", f"{booking['package']}  ·  {booking['offer']}"),
            ("Paid", f"RM {booking['total']:,.2f}  (card ending {booking['card_last4']})"),
        ]
        grid = ttk.Frame(card, style="Card.TFrame")
        grid.pack(fill="x", padx=60)
        for label, value in rows:
            line = ttk.Frame(grid, style="Card.TFrame")
            line.pack(fill="x", pady=5)
            ttk.Label(line, text=label, style="Muted.TLabel", width=18).pack(side="left")
            ttk.Label(line, text=value, style="Card.TLabel").pack(side="left")

        badge = tk.Label(card, text=f"  {booking['status'].upper()}  ", bg=bg, fg=fg,
                         font=("Segoe UI", 9, "bold"), pady=5)
        badge.pack(pady=(18, 4))
        ttk.Label(card, style="Muted.TLabel", wraplength=600, justify="center",
                  text="The hotel will confirm your booking. You can follow its status under Bookings, "
                       "or leave feedback under Reviews.").pack(pady=(0, 20))

        actions = ttk.Frame(card, style="Card.TFrame")
        actions.pack()
        ttk.Button(actions, text="View my bookings", style="Navy.TButton",
                   command=lambda: self.go_tab(2)).pack(side="left", padx=6)
        ttk.Button(actions, text="Leave feedback", style="Gold.TButton",
                   command=lambda: self.go_tab(3)).pack(side="left", padx=6)

    # ---------- bookings list (cards) ----------
    def build_bookings(self, parent):
        head = ttk.Frame(parent)
        head.pack(fill="x", pady=(0, 18))
        title = "All bookings (Booking Review)" if self.role == "admin" else "My bookings"
        ttk.Label(head, text=title, style="Title.TLabel").pack(side="left")
        self.bookings_list = ttk.Frame(parent)
        self.bookings_list.pack(fill="x")
        self.refresh_bookings()

    def refresh_bookings(self):
        if not hasattr(self, "bookings_list"):
            return
        for widget in self.bookings_list.winfo_children():
            widget.destroy()
        mine = [b for b in DB["bookings"] if self.role == "admin" or b["owner"] == self.user]
        if not mine:
            ttk.Label(self.bookings_list, style="Section.TLabel",
                      text="No bookings yet. Head to Book a Room to reserve your stay."
                      ).pack(anchor="w")
            return
        for b in reversed(mine):
            self._booking_card(b).pack(fill="x", pady=(0, 14))

    def _booking_card(self, b):
        bg, fg = STATUS_COLORS.get(b["status"], STATUS_COLORS["Pending"])
        card = tk.Frame(self.bookings_list, bg=CARD, highlightthickness=1,
                        highlightbackground=LINE, padx=24, pady=20)

        left = tk.Frame(card, bg=CARD)
        left.pack(side="left", fill="x", expand=True)
        tk.Label(left, text=f"{b['room']}  ·  Room {b['room_no']}", bg=CARD, fg=NAVY,
                 font=("Segoe UI", 15, "bold")).pack(anchor="w")
        tk.Label(left, text=f"{b['reference']}  ·  {b['name']}", bg=CARD, fg=MUTED,
                 font=F_SMALL).pack(anchor="w", pady=(2, 0))
        tk.Label(left, text=f"{b['check_in']:%d %b %Y}  →  {b['check_out']:%d %b %Y}"
                            f"   ·   {b['nights']} night(s)   ·   {b['adults']} adult(s), "
                            f"{b['children']} child(ren)",
                 bg=CARD, fg=TEXT, font=F_BODY).pack(anchor="w", pady=(12, 0))
        tk.Label(left, text=f"{b['package']}  ·  {b['offer']}", bg=CARD, fg=MUTED,
                 font=F_SMALL).pack(anchor="w", pady=(2, 0))

        right = tk.Frame(card, bg=CARD)
        right.pack(side="right", anchor="ne")
        tk.Label(right, text=f"  {b['status'].upper()}  ", bg=bg, fg=fg,
                 font=("Segoe UI", 8, "bold"), pady=4).pack(anchor="e")
        tk.Label(right, text=f"RM {b['total']:,.2f}", bg=CARD, fg=NAVY,
                 font=("Segoe UI", 16, "bold")).pack(anchor="e", pady=(10, 0))
        actions = tk.Frame(right, bg=CARD)
        actions.pack(anchor="e", pady=(10, 0))

        # SDF(1) Admin chain: Booking Confirm -> Check-in Confirm -> Check-out Confirm
        if self.role == "admin":
            if b["status"] == "Pending":
                ttk.Button(actions, text="Booking Confirm", style="Navy.TButton",
                           command=lambda: self.admin_confirm(b)).pack(side="left", padx=(0, 8))
            elif b["status"] == "Confirmed":
                ttk.Button(actions, text="Check-in Confirm", style="Navy.TButton",
                           command=lambda: self.admin_check_in(b)).pack(side="left", padx=(0, 8))
            elif b["status"] == "Checked In":
                ttk.Button(actions, text="Check-out Confirm", style="Gold.TButton",
                           command=lambda: self.admin_check_out(b)).pack(side="left", padx=(0, 8))

        if b["status"] not in ("Cancelled", "Checked Out"):
            ttk.Button(actions, text="Edit dates", style="Ghost.TButton",
                       command=lambda: self.edit_booking(b)).pack(side="left", padx=(0, 8))
            ttk.Button(actions, text="Cancel", style="Danger.TButton",
                       command=lambda: self.cancel_booking(b)).pack(side="left")
        return card

    def admin_confirm(self, booking):
        errors = confirm_booking(booking)
        if errors:
            messagebox.showwarning("Booking Confirm", "\n".join(errors))
            return
        self.refresh_bookings()

    def admin_check_in(self, booking):
        errors = confirm_check_in(booking)
        if errors:
            messagebox.showwarning("Check-in Confirm", "\n".join(errors))
            return
        self.refresh_bookings()

    def admin_check_out(self, booking):
        errors = confirm_check_out(booking)
        if errors:
            messagebox.showwarning("Check-out Confirm", "\n".join(errors))
            return
        self.refresh_bookings()

    def cancel_booking(self, booking):
        if booking["status"] == "Cancelled":
            return
        if messagebox.askyesno("Cancel booking", f"Cancel {booking['reference']} for {booking['name']}?"):
            booking["status"] = "Cancelled"
            self.refresh_bookings()

    def edit_booking(self, booking):
        text = simpledialog.askstring(
            "Edit dates", "New check-in and check-out (YYYY-MM-DD, YYYY-MM-DD):", parent=self)
        if not text:
            return
        try:
            ci_text, co_text = [part.strip() for part in text.split(",")]
            new_ci = parse_ui_date(ci_text)
            new_co = parse_ui_date(co_text)
            if not new_ci or not new_co:
                raise ValueError
        except ValueError:
            messagebox.showerror("Edit dates", "Use the format 2026-12-20, 2026-12-23")
            return
        errors = change_dates(DB["bookings"], booking, new_ci, new_co,
                              keep_status=(self.role == "admin"))
        if errors:
            messagebox.showerror("Edit dates", "\n".join(errors))
        else:
            messagebox.showinfo("Updated", "Dates updated.")
        self.refresh_bookings()

    # ---------- reviews / guest room reports ----------
    def build_reviews(self, parent):
        body = ttk.Frame(parent)
        body.pack(fill="x")
        self.reviews_list = ttk.Frame(body)
        self.reviews_list.pack(side="left", fill="both", expand=True, anchor="n")

        if self.role == "guest":
            form = ttk.Frame(body, style="Card.TFrame", padding=24)
            form.pack(side="left", fill="y", padx=(20, 0), anchor="n")
            ttk.Label(form, text="Feedback & Room Report", style="CardTitle.TLabel").pack(anchor="w")
            ttk.Label(form, style="Muted.TLabel", wraplength=240,
                      text="Guests can rate the stay and report any room issue.").pack(anchor="w", pady=(2, 8))
            self.rating_var = tk.StringVar(value="5")
            self.comment_var = tk.StringVar()
            box = ttk.Frame(form, style="Card.TFrame")
            box.pack(fill="x", pady=6)
            ttk.Label(box, text="RATING (1–5)", style="Field.TLabel").pack(anchor="w")
            ttk.Combobox(box, values=["1", "2", "3", "4", "5"], textvariable=self.rating_var,
                         state="readonly", font=F_BODY, width=28).pack(fill="x", ipady=5, pady=(4, 0))
            box = ttk.Frame(form, style="Card.TFrame")
            box.pack(fill="x", pady=6)
            ttk.Label(box, text="ROOM REPORT / COMMENT", style="Field.TLabel").pack(anchor="w")
            ttk.Entry(box, textvariable=self.comment_var, width=30, font=F_BODY).pack(
                fill="x", ipady=5, pady=(4, 0))
            ttk.Button(form, text="Submit feedback", style="Gold.TButton",
                       command=self.submit_review).pack(fill="x", pady=(16, 0))
        else:
            # Admin: no rating form; only review comment and feedback
            info = ttk.Frame(body, style="Card.TFrame", padding=24)
            info.pack(side="left", fill="y", padx=(20, 0), anchor="n")
            ttk.Label(info, text="Review Comment & Feedback", style="CardTitle.TLabel").pack(anchor="w")
            ttk.Label(info, style="Muted.TLabel", wraplength=260, justify="left",
                      text="Admins cannot rate the hotel. Use the buttons on each guest report "
                           "to reply, mark it resolved, or remove invalid reports.").pack(
                anchor="w", pady=(8, 12))
            ttk.Label(info, style="Muted.TLabel", wraplength=260, justify="left",
                      text="Automatic thank-you messages are sent to guests as soon as they "
                           "submit a room report.").pack(anchor="w")

        self.refresh_reviews()

    def refresh_reviews(self):
        if not hasattr(self, "reviews_list") or not self.reviews_list.winfo_exists():
            return
        for widget in self.reviews_list.winfo_children():
            widget.destroy()
        avg = average_rating(DB["reviews"])
        ttk.Label(self.reviews_list, style="Section.TLabel",
                  text=f"Average rating  {avg:.1f} / 5   ·   {len(DB['reviews'])} guest report(s)"
                  ).pack(anchor="w", pady=(0, 14))
        if not DB["reviews"]:
            ttk.Label(self.reviews_list, style="Muted.TLabel",
                      text="No guest room reports yet.").pack(anchor="w")
            return
        for r in reversed(DB["reviews"]):
            self._review_card(r).pack(fill="x", pady=(0, 14))

    def _review_card(self, r):
        card = ttk.Frame(self.reviews_list, style="Card.TFrame", padding=20)
        stars = "★" * r["rating"] + "☆" * (5 - r["rating"])
        top = ttk.Frame(card, style="Card.TFrame")
        top.pack(fill="x")
        tk.Label(top, text=stars, bg=CARD, fg=GOLD, font=("Segoe UI", 12)).pack(side="left")
        status = r.get("status", "Pending")
        bg, fg = REPORT_COLORS.get(status, REPORT_COLORS["Pending"])
        tk.Label(top, text=f"  {status.upper()}  ", bg=bg, fg=fg,
                 font=("Segoe UI", 8, "bold"), pady=3).pack(side="right")

        ttk.Label(card, text=r["name"], style="Heading.TLabel").pack(anchor="w", pady=(4, 0))
        ttk.Label(card, text=r["comment"], style="Card.TLabel", wraplength=700,
                  justify="left").pack(anchor="w", pady=(6, 0))

        reply = r.get("hotel_reply")
        if reply:
            tk.Label(card, text=f"Hotel reply: {reply}", bg=CHOSEN, fg=NAVY,
                     font=F_SMALL, padx=10, pady=6, wraplength=680, justify="left"
                     ).pack(anchor="w", pady=(10, 0))

        if self.role == "admin":
            actions = ttk.Frame(card, style="Card.TFrame")
            actions.pack(anchor="e", pady=(12, 0))
            if status != "Resolved":
                ttk.Button(actions, text="Mark Resolved", style="Navy.TButton",
                           command=lambda: self.admin_resolve_report(r)).pack(side="left", padx=(0, 8))
            ttk.Button(actions, text="Reply", style="Ghost.TButton",
                       command=lambda: self.admin_reply_report(r)).pack(side="left", padx=(0, 8))
            ttk.Button(actions, text="Delete", style="Danger.TButton",
                       command=lambda: self.admin_delete_report(r)).pack(side="left")
        return card

    def submit_review(self):
        if self.role != "guest":
            messagebox.showerror("Not allowed", "Admins cannot submit ratings or room reports.")
            return
        review, errors = add_review(DB["reviews"], self.user, self.rating_var.get(),
                                    self.comment_var.get())
        if errors:
            messagebox.showerror("Report not saved", "\n".join(errors))
            return
        self.comment_var.set("")
        self.refresh_reviews()
        messagebox.showinfo("Thank you", AUTO_THANK_YOU)

    def admin_resolve_report(self, review):
        review["status"] = "Resolved"
        self.refresh_reviews()

    def admin_reply_report(self, review):
        reply = simpledialog.askstring(
            "Reply to guest report", "Message to guest:",
            initialvalue=review.get("hotel_reply", ""), parent=self)
        if reply is None:
            return
        reply = reply.strip()
        if not reply:
            messagebox.showerror("Reply", "Reply message cannot be empty.")
            return
        review["hotel_reply"] = reply
        review["status"] = "Resolved"
        self.refresh_reviews()

    def admin_delete_report(self, review):
        if messagebox.askyesno("Delete report", f"Delete the room report from '{review['name']}'?"):
            if review in DB["reviews"]:
                DB["reviews"].remove(review)
            self.refresh_reviews()

    # ---------- admin (Admin Assign + Users) ----------
    def build_admin(self, parent):
        body = ttk.Frame(parent)
        body.pack(fill="x")

        # Left side: Pending Admin Requests (Waiting Assign) + Users
        left_col = ttk.Frame(body)
        left_col.pack(side="left", fill="both", expand=True, anchor="n")

        pending_card = ttk.Frame(left_col, style="Card.TFrame", padding=20)
        pending_card.pack(fill="x", pady=(0, 18))
        ttk.Label(pending_card, text="Waiting Assign — Admin Registrations",
                  style="CardTitle.TLabel").pack(anchor="w", pady=(0, 8))
        self.pending_admin_tree = ttk.Treeview(
            pending_card, columns=("user", "email"), show="headings", height=4)
        self.pending_admin_tree.heading("user", text="Name / Username")
        self.pending_admin_tree.heading("email", text="Gmail / Email")
        self.pending_admin_tree.column("user", width=220)
        self.pending_admin_tree.column("email", width=280)
        self.pending_admin_tree.pack(fill="x")
        pa_actions = ttk.Frame(pending_card, style="Card.TFrame")
        pa_actions.pack(fill="x", pady=(10, 0))
        ttk.Button(pa_actions, text="Assign New Admin", style="Navy.TButton",
                   command=self.assign_admin_clicked).pack(side="right")

        table = ttk.Frame(left_col, style="Card.TFrame", padding=24)
        table.pack(fill="both", expand=True, anchor="n")
        ttk.Label(table, text="Users", style="CardTitle.TLabel").pack(anchor="w", pady=(0, 10))

        self.user_tree = ttk.Treeview(table, columns=("user", "role"), show="headings", height=10)
        self.user_tree.heading("user", text="Username")
        self.user_tree.heading("role", text="Role")
        self.user_tree.column("user", width=260)
        self.user_tree.column("role", width=140, anchor="center")
        self.user_tree.pack(fill="both", expand=True)

        # Delete Button Area
        actions = ttk.Frame(table, style="Card.TFrame")
        actions.pack(fill="x", pady=(12, 0))
        ttk.Button(actions, text="Delete selected user", style="Danger.TButton",
                   command=self.delete_user_clicked).pack(side="right")

        form = ttk.Frame(body, style="Card.TFrame", padding=24)
        form.pack(side="left", fill="y", padx=(20, 0), anchor="n")
        ttk.Label(form, text="Add user", style="CardTitle.TLabel").pack(anchor="w")
        # Bind StringVars to instances so they are not garbage-collected.
        self.new_user_var = tk.StringVar()
        self.new_pass_var = tk.StringVar()
        self.new_user = self._field(form, "Username", self.new_user_var, width=28)
        self.new_pass = self._field(form, "Password", self.new_pass_var, show="*", width=28)
        self.new_role = tk.StringVar(value="guest")
        box = ttk.Frame(form, style="Card.TFrame")
        box.pack(fill="x", pady=6)
        ttk.Label(box, text="ROLE", style="Field.TLabel").pack(anchor="w")
        ttk.Combobox(box, values=["guest", "admin"], textvariable=self.new_role,
                     state="readonly", font=F_BODY, width=26).pack(fill="x", ipady=5, pady=(4, 0))
        ttk.Button(form, text="Add user", style="Gold.TButton",
                   command=self.add_user_clicked).pack(fill="x", pady=(16, 0))
        self.refresh_users()

    def refresh_users(self):
        self.user_tree.delete(*self.user_tree.get_children())
        for name, info in DB["users"].items():
            self.user_tree.insert("", "end", values=(name, info["role"]))
        if hasattr(self, "pending_admin_tree") and self.pending_admin_tree.winfo_exists():
            self.pending_admin_tree.delete(*self.pending_admin_tree.get_children())
            for req in DB["pending_admins"]:
                self.pending_admin_tree.insert("", "end",
                                               values=(req["username"], req.get("email", "")))

    def assign_admin_clicked(self):
        selection = self.pending_admin_tree.selection()
        if not selection:
            messagebox.showwarning("Assign New Admin",
                                   "Select a Waiting Assign request first.")
            return
        username = self.pending_admin_tree.item(selection[0])["values"][0]
        errors = assign_pending_admin(DB["users"], DB["pending_admins"], username)
        if errors:
            messagebox.showerror("Assign New Admin", "\n".join(errors))
            return
        self.refresh_users()
        messagebox.showinfo("Assign New Admin",
                            f"'{username}' is now assigned as an admin.")

    def add_user_clicked(self):
        errors = add_user(DB["users"], self.new_user_var.get(), self.new_pass_var.get(),
                          self.new_role.get())
        if errors:
            messagebox.showerror("User not added", "\n".join(errors))
            return
        self.new_user_var.set("")
        self.new_pass_var.set("")
        self.refresh_users()
        messagebox.showinfo("User added", "The new account can now sign in.")

    def delete_user_clicked(self):
        selection = self.user_tree.selection()
        if not selection:
            messagebox.showwarning("Delete user", "Please select a user from the table to delete.")
            return

        # Get the selected row's values
        item = self.user_tree.item(selection[0])
        username = item["values"][0]
        role = item["values"][1]

        # Safety Check 1: Don't let the admin delete themselves while logged in
        if username == self.user:
            messagebox.showerror("Delete user", "You cannot delete the account you are currently logged in as.")
            return

        # Safety Check 2: Don't delete the last admin
        if role == "admin":
            admin_count = sum(1 for u in DB["users"].values() if u["role"] == "admin")
            if admin_count <= 1:
                messagebox.showerror("Delete user", "Cannot delete the last remaining admin account.")
                return

        # Ask for confirmation
        if messagebox.askyesno("Delete user", f"Are you sure you want to permanently delete the user '{username}'?"):
            if username in DB["users"]:
                del DB["users"][username]

            self.refresh_users()
            messagebox.showinfo("Deleted", f"User '{username}' has been removed.")


# ============================ START ============================
if __name__ == "__main__":
    if "--test" in sys.argv:
        run_tests()
    else:
        HotelApp().mainloop()