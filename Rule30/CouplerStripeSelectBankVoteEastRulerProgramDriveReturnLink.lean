import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnTile

/-! The next address can be retained or taken from any of
three physical output sites. No connector receives an incoming
address as an initialization parameter. Its four parts read
only a tag, d, z and u respectively, with optional bypass. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

inductive Route where
  | hold
  | data
  | sum
  | branch
  deriving DecidableEq

structure Order where
  entry : Entry
  route : Route
  deriving DecidableEq

def choose (p : Route) (a d z u : Bool) :=
  match p with
  | .hold => a
  | .data => d
  | .sum => z
  | .branch => u

def forward (a : Bool) (r : Order) :=
  let v := updateBit r.entry a
  choose r.route a v (r.entry.z ^^ v) (r.entry.u ^^ (r.entry.z || v))

def testTag (k : Tag) : List Bool :=
  bits 12 (match k with | .keep => 0b101000000000 | .low => 2 | .high => 0)

def addBit (b : Bool) : List Bool := bits 6 (if b then 2 else 0)

def mix (p : Route) (b : Bool) : List Bool :=
  bits 12 (match p with
           | .sum => if b then 2 else 0
           | .branch => if b then 0b100100000000 else 0
           | _ => 0)

def link (r : Order) :=
  let e := r.entry
  testTag (if r.route == .hold then .high else e.tag) ++
    addBit (!(r.route == .hold) && e.d) ++ mix r.route e.z ++
    addBit ((r.route == .branch) && e.u)

def record (r : Order) := tile r.entry ++ link r

private theorem widths {w u : List Bool} {m n : Nat} (h : w.length=m) (g : u.length=n) :
    (w++u).length=m+n := by rw [List.length_append,h,g]

@[simp] theorem linkWidth (r : Order) : (link r).length=36 :=
  widths (widths (widths (length _ _) (length _ _)) (length _ _)) (length _ _)

@[simp] theorem recordWidth (r : Order) : (record r).length=66 :=
  widths (tileLength r.entry) (linkWidth r)

theorem append (s : List Pin) (w u : List Bool) :
    scan s (w++u)=scan (scan s w) u := by simp [scan]

theorem compareTag (a : Bool) (k : Tag) :
    scan (port a) (testTag k)=port (mask k a) := by
  cases k <;> decide +revert +kernel

theorem combine (a b : Bool) :
    scan (port a) (addBit b)=port (b ^^ a) := by decide +revert +kernel

theorem combineZ (a b : Bool) (p : Route) :
    scan (port a) (mix p b)=port (choose p a a (b ^^ a) (b || a)) := by
  cases p <;> decide +revert +kernel

theorem pass (a : Bool) (r : Order) : scan (port a) (record r)=port (forward a r) := by
  simp only [record,link,append,relay,compareTag,combine,combineZ]
  rcases r with ⟨⟨k,d,z,u⟩,p⟩
  cases k <;> cases p <;> decide +revert +kernel

def program : List Order → List Bool
  | [] => []
  | r::rs => record r ++ program rs

@[simp] theorem width (rs : List Order) :
    (program rs).length=66*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [program,ih,Nat.mul_succ,Nat.add_comm]

theorem join (rs ss : List Order) :
    program (rs++ss)=program rs++program ss := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [program,ih,List.append_assoc]

theorem steps (a : Bool) (rs : List Order) :
    scan (port a) (program rs)=port (rs.foldl forward a) := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih => rw [program,append,pass,ih,List.foldl_cons]

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
