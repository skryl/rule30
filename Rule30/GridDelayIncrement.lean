import Rule30.GridDelayFullAdder

/-!
A word of five cells at the end of an arbitrary number of Drift laps
reveals a two-bit register. One tick later the pulse supplies its
control bit. Seven more ticks either keep the register or increment
it modulo four. Both inputs can be set independently in diagnostics.
-/
namespace Rule30.Grid.DelayWord.Increment
open HiddenTile (Strip tick)
open ForwardLoom.Weave (tip)
open Receiver (state evolved)
open Ruler (frame)

abbrev Digit := Fin 4

def raw (a : Digit) := 24+2*(1-a.val%2)+a.val/2
def enc (a : Digit) := 2*(a.val%2)+a.val/2
def add (a : Digit) (s : Bool) : Digit := ⟨(a.val+s.toNat)%4,by omega⟩
def sum (a h : Digit) (s : Bool) : Digit := ⟨(a.val+h.val+s.toNat)%4,by omega⟩
def phase (s : Bool) (h : Digit) := 19+26*s.toNat+34*h.val
def program (s : Bool) := if s then 0x1533 else 0xa1a9
def packed (a : Digit) (s : Bool) := 4*program s+enc a

theorem decoded : ∀ a b : Digit, enc a=enc b ↔ a=b := by decide

theorem period : ∀ a : Digit,raw a<2^5 ∧ state 5 (raw a) 136=raw a := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem entry : ∀ (a h : Digit) (s : Bool),
    tick (2^5*tip s+state 5 (raw a) (phase s h))%2^18=packed (sum a h s) s := by
  decide +kernel

theorem operation : ∀ (a : Digit) (s : Bool),
    (tick (packed a s)).testBit 2=(!s) ∧
    evolved 8 (packed a s)%4=enc (add a s) ∧
    evolved 7 (tick (packed a s) ^^^ 2^2)%4=enc (add a (!s)) := by
  decide +kernel

def replacePair (x : Row) (r : Int) (a : Digit) :=
  Receiver.place x (r-3) 2 (enc a)

def Ready (x : Row) (r : Int) (a : Digit) (s : Bool) :=
  Strip x (r-5) 18 (packed a s)
def Holds (x : Row) (r : Int) (a : Digit) := Strip x (r-5) 2 (enc a)

theorem holds {x : Row} {r : Int} {a : Digit} {s : Bool} (f : Ready x r a s) :
    Holds x r a :=
  Strip.trim f (by decide) ((show ∀ a s, packed a s%2^2=enc a by decide) a s)

theorem replaced {x : Row} {r : Int} {a : Digit} {s : Bool} (f : Ready x r a s)
    (q : Digit) : Ready (replacePair x r q) r q s := by
  have e : ∀ (a q : Digit) (s : Bool) (i : Fin 18),
      (if i.val<2 then (enc q).testBit i.val else (packed a s).testBit i.val)=
        (packed q s).testBit i.val := by decide +kernel
  intro i hi
  rw [replacePair,Receiver.place,f _ hi,
    show (r-5+↑i-(r-3-↑(2:Nat))).toNat=i by omega]
  simp only [show r-3-↑(2:Nat)≤r-5+↑i ∧ r-5+↑i<r-3 ↔ i<2 by omega]
  exact e a q s ⟨i,hi⟩

theorem effect {x : Row} {r : Int} {a : Digit} {s : Bool} (f : Ready x r a s) :
    frame x 1 (r-3)=(!s) ∧ Holds (frame x 8) r (add a s) ∧
    Holds (frame (Receiver.flip (frame x 1) (r-3)) 7) r (add a (!s)) := by
  have j : Strip (frame x 1) (r-5) 16 (tick (packed a s)) := Receiver.cone f 1
  have c := j 2 (by decide)
  rw [show r-5+↑(2:Nat)=r-3 by omega,(operation ..).1] at c
  have b := Receiver.toggle j 2
  rw [show r-5+↑(2:Nat)=r-3 by omega] at b
  exact ⟨c,(Receiver.cone f 8).trim (by decide) (operation ..).2.1,
    (Receiver.cone b 7).trim (by decide) (operation ..).2.2⟩

/-- The pulse may be in either phase. Replacing just the two stored
bits at the first date and a single control bit at the next date
performs the requested operation on the requested operand. -/
theorem assign {x : Row} {r : Int} {a : Digit} {s : Bool} (h : Ready x r a s)
    (q : Digit) (c : Bool) :
    let y := replacePair x r q
    let z := replace (frame y 1) (r-3) (!c)
    Holds (frame z 7) r (add q c) := by
  let y := replacePair x r q
  have f := effect (replaced h q)
  by_cases v : c=s
  · have z : replace (frame y 1) (r-3) (!c)=frame y 1 := by
      funext i
      by_cases i0 : i=r-3
      · rw [i0,replace,if_pos rfl,v]
        exact f.1.symm
      rw [replace,if_neg i0]
    dsimp only
    rw [z,←Ruler.add,v]
    exact f.2.1
  have b : c=(!s) := by cases c <;> cases s <;> simp_all
  have z : replace (frame y 1) (r-3) (!c)=Receiver.flip (frame y 1) (r-3) := by
    funext i
    have r0 : frame y 1 (r-3)=(!s) := f.1
    by_cases i0 : i=r-3
    · rw [i0,replace,Receiver.flip,r0,b]
    rw [replace,Receiver.flip,if_neg i0,if_neg i0]
  dsimp only
  rw [z,b]
  exact f.2.2

def residue (x : Word) (k : Nat) : Digit :=
  ⟨(Drift.seed x+(if Drift.direction x then k else 3*k))%4,by omega⟩

def row (x : Word) (k : Nat) (a : Digit) :=
  Receiver.place (Drift.row x) (Drift.ray k) 5 (raw a)

theorem schedule (x : Word) (k : Nat) :
    Drift.arrival x k%136=phase (Drift.direction x) (residue x k)%136 := by
  cases e : Drift.direction x
  · rw [(Drift.forward x e k).2,phase]
    simp [residue,e]
    rw [Nat.mod_eq_of_lt (a:=19+34*((Drift.seed x+3*k)%4)) (by omega)]
    omega
  rw [(Drift.backward x e k).2,phase]
  simp [residue,e]
  have z : (725+34*Drift.seed x+37706*k)%136=(45+34*((Drift.seed x+k)%4))%136 := by
    rw [show 725+34*Drift.seed x+37706*k=45+34*((Drift.seed x+k)%4)+
      136*(5+277*k+(Drift.seed x+k)/4) by omega,Nat.add_mul_mod_self_left]
  exact z

theorem live (x : Word) (k : Nat) (a : Digit) :
    let s := Drift.direction x
    let q := sum a (residue x k) s
    Ready (frame (row x k a) (Drift.arrival x k+1)) (Drift.ray k) q s := by
  have u := Receiver.waiting_pair (Drift.idle_pair x k) (period a).1 _
    (Nat.le_refl (Drift.arrival x k))
  rw [Receiver.wrapped (by decide) (by decide) (period a).2,schedule,
    ←Receiver.wrapped (by decide) (by decide) (period a).2] at u
  have v : ForwardLoom.Weave.pulse (frame (row x k a) (Drift.arrival x k))
      (Drift.ray k) (Drift.direction x) := by
    intro i l
    rw [row,Receiver.same _ _ _ _ _ _ (by omega)]
    exact (Drift.hot x k).2 i l
  have h := HiddenTile.Pace.join u v (Receiver.small (period a).1 _)
  exact h.next.trim (by decide) (entry ..)

theorem automatic (x : Word) (k : Nat) (a : Digit) :
    let s := Drift.direction x
    let q := sum a (residue x k) s
    let r := Drift.ray k
    let t := Drift.arrival x k
    let y := row x k a
    Holds (frame y (t+1)) r q ∧ frame y (t+2) (r-3)=(!s) ∧
      Holds (frame y (t+9)) r (add q s) := by
  have b := live x k a
  have v := effect b
  rw [←Ruler.add,←Ruler.add] at v
  exact ⟨holds b,v.1,v.2.1⟩

end Rule30.Grid.DelayWord.Increment
