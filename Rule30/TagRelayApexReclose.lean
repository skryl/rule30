import Rule30.TagRelayApexRecloseLand
import Rule30.TagRelayApexBusyRead
import Rule30.TagRelayApexFeedbackReceive

/-! Feedback from the channel. A complete loss leaves label six
in the physical arrival slot. This sends the next 0110 to a closed
gate. One more visit reopens the gate automatically. -/
namespace Rule30.TagRelay.Apex.Reclose
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready phase)
open Sustain (Faults arriving)
open Rule30.Packet (Has)
open Rotor.Front.Pair.Compass (Lane stock)
open Ruler (frame)
set_option maxHeartbeats 6000000

def loop : Feedback.Loop := ⟨Land.finish,4,by decide⟩
def visit : Nat := 17036
def code (i : Nibble) : Nibble := [0,8,3,14,4,5,6,11,15,9,10,7,12,13,2,2][i.val]!
def Prepared (x : Row) (i : Nibble) := loop.Prepared x (code i)
abbrev state (e : Faults) (i : Nibble) (n : Nat) := loop.state e (code i) n
abbrev Real (i j : Nibble) := j=code i ∨ i=5 ∧ j=9
def move (j : Nibble) (a : Guardian.Mode) := phase (Land.arrive (arriving j a)) 4

variable {x : Row} {i j : Nibble}

theorem cost : loop.visit=visit := rfl

theorem branch (i j : Nibble) (a : Guardian.Mode) (h : i∈Busy.labels) (q : Real i j) :
    Real (Busy.move i) (move j a) := by cases a <;> decide +revert +kernel

theorem represented (h : i∈Busy.seeds) (e : Faults) (n : Nat) :
    Real (Busy.position i n) (state e i n) := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    rw [Busy.next]
    exact branch _ _ (e n) (Busy.stays i (Busy.listed h) n) ih

theorem encoding : ∃e : Encoding,∀i : Nibble,i∈Busy.seeds →
    Prepared (e.row (Busy.input i)) i := by
  obtain ⟨e,h⟩ := loop.encoding (fun w => code (Busy.choose w))
  refine ⟨e,fun i a => ?_⟩
  have g := h (Busy.input i)
  have b : ∀j : Nibble,j∈Busy.seeds → Busy.choose (Busy.input j)=j :=
    by decide +kernel
  rwa [b _ a] at g

private theorem other (h : Trigger x 14) (j : Nat) (l : j<5) :
    frame x 1021 (-1161+↑j)=(Busy.strip 14).testBit j := by
  have g : Lane .right (frame x 435) 525 (-528) := h.entered.2
  have u := Ash.corridor g (r:=586) (i:= -1161+↑j) (by omega)
  rw [←Ruler.add,show 435+586=1021 by omega,
    show 525+586=1111 by omega] at u
  rw [u]
  exact (show ∀a : Fin 5,stock 1111 (-1161+↑a.val)=(Busy.strip 14).testBit a.val
    by decide +kernel) ⟨j,l⟩

private theorem packet (g : Ready x (Land.finish.issue 4 loop.tape) j)
    (h : j∈Busy.labels ∨ j=14) : Has (run x 1683) (-785) 5 (Busy.strip j) := by
  rcases h with a|rfl
  · exact Busy.packet (f:=Land.finish) (k:=4) g a
  obtain ⟨z,u,e⟩ := Busy.conduit (f:=Land.finish) (k:=4) g
  intro j l
  have p := e (1903+j)
  rw [show (-2688:Int)+↑(1903+j)= -785+↑j by omega,
      show (-3064:Int)+↑(1903+j)= -1161+↑j by omega] at p
  exact (other u j l).symm.trans p.symm



theorem wire_labels (i j : Nibble) (h : i∈Busy.labels) (a : Real i j) :
    (j∈Busy.labels ∨ j=14) ∧
    Busy.data j=(if i=Busy.closed ∨ i=5 then 6 else if i=Busy.zero then 1 else 0) ∧
    (j=5 → i=5) := by decide +revert +kernel

theorem gate (g : Prepared x i) (h : i∈Busy.seeds) (e : Faults) (n : Nat) :
    Has (loop.trial x e (visit*n+1683)) (-784) 4
      (if (Busy.current i n).tape.take 4=Rotor.Front.Pair.Compass.Siren.flag then 6 else
        if Busy.position i n=Busy.zero then 1 else 0) ∧
    loop.trial x e (visit*n+1683) (-785)=decide (state e i n≠5) := by
  have b := wire_labels _ _ (Busy.stays i (Busy.listed h) n) (represented h e n)
  have q := packet (loop.launch (loop.boundary g e n)) b.1
  have a := b.2.1
  have z := Busy.mark h n
  unfold Busy.requested at z
  simp only [←z] at a
  rw [←cost,loop.before x e n (by decide),←a]
  constructor
  · intro j l
    have p := (show ∀v : Nibble,∀r : Fin 4,(Busy.data v).testBit r.val=
        (Busy.strip v).testBit (1+r.val) by decide +kernel) (state e i n) ⟨j,l⟩
    dsimp only at p
    rw [p,state,q (1+j) (by omega),show (-785:Int)+↑(1+j)= -784+↑j by omega]
  have p := (show ∀v : Nibble,(Busy.strip v).testBit 0=decide (v≠5)
      by decide +kernel) (state e i n)
  exact (q 0 (by decide)).symm.trans p

theorem first (e : Faults) : state e Busy.start 3=9 ∧ state e Busy.start 4=5 := by
  have r := represented (i:=Busy.start) (by decide) e 3
  rw [Busy.missed] at r
  have a : state e Busy.start 3=9 := by
    rcases r with q|⟨p,_⟩
    · exact q
    exact False.elim ((by decide : Busy.closed≠5) p)
  refine ⟨a,?_⟩
  change move (state e Busy.start 3) (e 3)=5
  rw [a];cases e 3 <;> decide +kernel

theorem train (e : Faults) (n : Nat) (l : 3≤n) :
    state e Busy.start n=9 ∨ state e Busy.start n=5 := by
  by_cases b : n=3
  · exact .inl (b.symm ▸ (first e).1)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 4≤n by omega)
  have r := represented (i:=Busy.start) (by decide) e (4+k)
  rw [Busy.train] at r
  rcases r with q|⟨_,p⟩
  · exact .inr q
  exact .inl p

theorem feedback (e : Faults) (n : Nat) (l : 3≤n) :
    state e Busy.start (n+1)=9 ↔ state e Busy.start n=5 ∧ e n=.blank := by
  change move (state e Busy.start n) (e n)=9 ↔ _
  rcases train e n l with q|q <;> rw [q] <;> cases e n <;> decide +kernel

theorem opens (e : Faults) (n : Nat) (l : 3≤n) (h : state e Busy.start n=9) :
    state e Busy.start (n+1)=5 := by
  rcases train e (n+1) (by omega) with b|b
  · have d := ((feedback e n l).mp b).1
    rw [h] at d
    contradiction
  exact b

end Rule30.TagRelay.Apex.Reclose
