import Rule30.DoubleRelayBobbinTrackSevenWheel

/-! Five logical states on the Diagonal. Reserve label 4 for the
permanent alarm and use the quiet bypass 8 for a phase-dependent
insensitive state. The next label encodes the next phase. -/
namespace Rule30.TrackChime.Seven.Spare
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open ForwardLoom.B75.Diagonal (data enable agrees)
open Wheel (Phase phase date)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 2000000
open ForwardLoom.B75.Diagonal (issue accepts result sample live read pad cost tiny inverse back)
open Packet (evolve)
open Routing.Op (LeftEq)
open Beat (silent empty)
open Beacon (Blank)
open TagRelay.Sixteen.Switch (Table)

abbrev State := Fin 5

structure Program where
  next : Phase → State → Bool → State
  quiet : Phase → Fin 4
  spare : ∀r b,next r (quiet r).castSucc b=next r (quiet r).castSucc false
  closed : ∀r b,next r 4 b=4

def swap (k : Fin 4) (s : State) : State :=
  if s=0 then k.castSucc else if s=k.castSucc then 0 else s

def label (s : State) : Nibble := [8,5,6,9,4][s.val]!
def active (s : State) := decide (s≠0 ∧ s≠4)
def encode (p : Program) (r : Phase) (s : State) := label (swap (p.quiet r) s)
def request (p : Program) (r : Phase) (s : State) := active (swap (p.quiet r) s)
def out (i : Nibble) : State :=
  if i=11 then 0 else if i=12 ∨ i=10 then 1 else if i=13 ∨ i=6 then 2 else
  if i=14 ∨ i=8 then 3 else 4
def high (i : Nibble) := decide (i=10 ∨ i=6 ∨ i=8)
def recover (p : Program) (r : Phase) (i : Nibble) :=
  p.next r (swap (p.quiet r) (out i)) (high i)
def table (p : Program) (r q : Phase) : Table :=
  fun i => inverse (encode p q (recover p r i))
def slot (p : Program) (r q : Phase) (y : Row) :=
  issue ((Bridge.compile (table p r q)).tape (Sequence.lay pad y))

theorem inv (k : Fin 4) (s : State) : swap k (swap k s)=s :=
  by decide +revert +kernel

theorem safe (s : State) : accepts (label s) := by unfold accepts;decide +revert +kernel

theorem label_ok (s : State) (b : Bool) :
    let i := result (label s) b
    out i=s ∧ high i=(active s && b) ∧ (i=5 ↔ s=4) := by decide +revert +kernel

theorem flag (p : Program) (r : Phase) (s : State) (b : Bool) :
    result (encode p r s) b=5 ↔ s=4 := by
  have h : ∀k : Fin 4,∀t : State,swap k t=4 ↔ t=4 := by decide +kernel
  exact (label_ok _ _).2.2.trans (h _ _)

theorem quiet_at (p : Program) (r : Phase) (s : State) (b : Bool)
    (m : request p r s=false) : p.next r s b=p.next r s false := by
  have h : ∀k : Fin 4,∀t : State,active (swap k t)=false → t=k.castSucc ∨ t=4 :=
    by decide +kernel
  rcases h _ _ m with e|e
  · rw [e,p.spare]
  rw [e,p.closed,p.closed]

theorem sig (s : State) (b : Bool) :
    let i := result (label s) b
    26≤Holly.Home.Sixteen.span i ∧ (evolve (code i) 7).testBit 10=high i ∧
      (evolve (code i) 8).testBit 9=active s := by decide +revert +kernel

variable {p : Program} {r q : Phase} {x y : Row} {s : State} {t : Nat}

theorem line (g : Ready x (issue y) (encode p r s)) :
    sample x=high (result (encode p r s) (read x (encode p r s))) ∧
    live x=request p r s := by
  have h := (ForwardLoom.B75.Diagonal.returned g (safe _)).word
  obtain ⟨l,u,v⟩ := sig (swap (p.quiet r) s) (read x (encode p r s))
  have f := h.after (m:=11) 7 (by exact Nat.le_trans (show 11+2*7≤26 by decide) l)
  have k := h.after (m:=10) 8 (by exact Nat.le_trans (show 10+2*8≤26 by decide) l)
  rw [←run_add] at f k
  exact ⟨(f 10 (by decide)).symm.trans u,(k 9 (by decide)).symm.trans v⟩

theorem slotSame (p : Program) (r q : Phase) {j : Int} (a : j<0)
    (g : ∀k : Int,j+1048576≤k → k<0 → x k=y k) :
    slot p r q x j=slot p r q y j := by
  apply ForwardLoom.B75.Diagonal.same a
  intro u hj b
  apply (Bridge.compile (table p r q)).same b
  intro v d c
  apply Sequence.same pad c
  intro k e f
  rw [cost] at e
  change u+↑(541678:Nat)≤v at d
  exact g _ (by omega) f

theorem step (g : Ready x (slot p r q y) (encode p r s)) :
    Ready (run x 1048576) y (encode p q (p.next r s (sample x))) := by
  have a := ForwardLoom.B75.Diagonal.returned g (safe _)
  have d := Bridge.update (table p r q) a
  have b := Sequence.send d
  have z := (label_ok (swap (p.quiet r) s) (read x (encode p r s))).1
  change out (result (encode p r s) (read x (encode p r s)))=swap (p.quiet r) s at z
  rw [←run_add,←run_add,table,back,recover,z,inv,←(line g).1,cost] at b
  exact b

theorem blank (g : Ready x (slot p r q y) i) : Blank x :=
  empty (z:=ForwardLoom.B75.Diagonal.plate) (n:=1081)
    (y:=(Bridge.compile (table p r q)).tape (Sequence.lay pad y)) g (by decide)

theorem detector (g : Ready x (slot p r q y) (encode p r s)) (b : Blank (run x 1048576))
    (dense : Bool) (a : t<1048576) :
    test count dense x t ↔ s=4 ∧ t=15679 := by
  have u := ForwardLoom.B75.Diagonal.returned g (safe _)
  have d := Bridge.update (table p r q) u
  have f := Beacon.Long.complete (table p r q) u
  change Beacon.Long.Frame count (run x 13570) 541678 (result (encode p r s) (read x (encode p r s))) at f
  have e := silent tiny d (by rw [←run_add,←run_add,cost]; exact b) dense
  by_cases j : t<13570
  · exact iff_of_false (fun v => Beacon.Long.gap v j (by unfold count;omega) f.blank) (by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt j)
  rw [Beacon.Long.shift]
  by_cases k : v<541678
  · rw [f.exact e.1 _ k,flag]
    exact and_congr_right (fun _ => by omega)
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt k)
  rw [Beacon.Long.shift]
  exact iff_of_false (e.2 w (by rw [cost];omega)) (by omega)

end Rule30.TrackChime.Seven.Spare
