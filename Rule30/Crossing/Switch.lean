import Rule30.Crossing.Tail

/-!
A receiver with datum u and a sender with datum v occupy a six-cell
packet. The sender writes across two intervening rays. The receiver
combines the message with u. Another six-cell packet is preloaded with
ones. The receiver's input u chooses which of that pair of cells can
change when the combined message arrives.
-/
namespace Rule30.PhaseReader.Memory.Route.Switch
open Packet Plan.Packed Routing Strip

def packet (u v : Bool) : Nat := 46+u.toNat+16*v.toNat
def bank (x : Row) (u v : Bool) := Has x 0 6 (packet u v)
def block : Op := ⟨28,42,0x20f1296117c,0⟩

def tap (x : Row) (i : Int) (b : Bool) : Row :=
  fun j => x j ^^ (decide (j=i) && b)

def send (x : Row) := front x 1
def receive (x : Row) (a : Bool) := front (tap (send x) 4 a) 1
def read (x : Row) (a b : Bool) := front (tap (receive x a) 2 b) 1
def result (x : Row) (a b c : Bool) := tap (read x a b) 0 c
def after (x : Row) := atSite (front x 25) (-42)
def deliver (x : Row) (a b c : Bool) := after (result x a b c)

def low (u q : Bool) := !u || q
def high (u q : Bool) := u || !q
def message (u v a b c : Bool) := u ^^ v ^^ a ^^ b ^^ c

variable {x : Row} {u v : Bool}

theorem bank.cells (h : bank x u v) :
    x 0 = u ∧ x 1 = true ∧ x 2 = true ∧ x 3 = true ∧ x 4 = v ∧ x 5 = true := by
  refine ⟨(h 0 (by decide)).symm.trans ?_,(h 1 (by decide)).symm.trans ?_,
    (h 2 (by decide)).symm.trans ?_,(h 3 (by decide)).symm.trans ?_,
    (h 4 (by decide)).symm.trans ?_,(h 5 (by decide)).symm.trans ?_⟩ <;>
    cases u <;> cases v <;> decide

theorem bank.writes (h : bank x u v) (a b c : Bool) :
    send x 4 = !v ∧ receive x a 2 = (!v ^^ a) ∧
    read x a b 0 = (u ^^ v ^^ a ^^ b) ∧
    result x a b c 0 = message u v a b c := by
  obtain ⟨p₀,p₁,p₂,p₃,p₄,p₅⟩ := h.cells
  have t0 : send x 0 = !u := by
    change (x 0 ^^ (x 1 || x 2)) = !u
    simp [p₀,p₁]
  have t1 : send x 1 = false := by
    change (x 1 ^^ (x 2 || x 3)) = false
    simp [p₁,p₂]
  have t2 : send x 2 = false := by
    change (x 2 ^^ (x 3 || x 4)) = false
    simp [p₂,p₃]
  have t3 : send x 3 = false := by
    change (x 3 ^^ (x 4 || x 5)) = false
    simp [p₃,p₅]
  have t4 : send x 4 = !v := by
    change (x 4 ^^ (x 5 || x 6)) = !v
    simp [p₄,p₅]
  have r0 : receive x a 0 = !u := by
    change (tap (send x) 4 a 0 ^^ (tap (send x) 4 a 1 || tap (send x) 4 a 2)) = !u
    simp [tap,t0,t1,t2]
  have r1 : receive x a 1 = false := by
    change (tap (send x) 4 a 1 ^^ (tap (send x) 4 a 2 || tap (send x) 4 a 3)) = false
    simp [tap,t1,t2,t3]
  have r2 : receive x a 2 = (!v ^^ a) := by
    change (tap (send x) 4 a 2 ^^ (tap (send x) 4 a 3 || tap (send x) 4 a 4)) = _
    simp [tap,t2,t3,t4]
  have s : read x a b 0 = (u ^^ v ^^ a ^^ b) := by
    change (tap (receive x a) 2 b 0 ^^
      (tap (receive x a) 2 b 1 || tap (receive x a) 2 b 2)) = _
    simp [tap,r0,r1,r2] <;> cases u <;> cases v <;> cases a <;> cases b <;> decide
  exact ⟨t4,r2,s,by simp [result,tap,s,message]⟩

theorem ordinary (x : Row) : deliver x false false false = block.turn x := by
  have e (z : Row) (i : Int) : tap z i false = z := by funext j;simp [tap]
  rw [deliver,after,result,read,receive,send,e,e,e,← combine,← combine,← combine,
    Connect.turn_eq]
  rfl

theorem choose (u q : Bool) :
    (if u then low u q else high u q) = (u == q) ∧
    (if u then high u q else low u q) = true := by
  cases u <;> cases q <;> decide

theorem selected (u v a b c : Bool) :
    let q := message u v a b c
    let r := message u v a b (!c)
    low u r = (low u q ^^ u) ∧ high u r = (high u q ^^ !u) := by
  cases u <;> cases v <;> cases a <;> cases b <;> cases c <;> decide

theorem preloaded (h : block.Present x) :
    bank (atSite (front x 5) (-42)) true true := by
  have p := (h.after (m:=6) 5 (by decide)).replace
    (m:=6) (b:=packet true true) (by decide) (by decide +kernel)
  intro i hi
  rw [p _ hi,atSite,front]
  congr 1;change -(42:Int)+↑(5:Nat)+_ = _;omega

end Rule30.PhaseReader.Memory.Route.Switch
