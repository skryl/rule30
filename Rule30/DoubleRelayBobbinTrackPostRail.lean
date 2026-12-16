import Rule30.DoubleRelayBobbinTrackLatchDuoEastIntervention

/-! Exact western clearance for a one-cell-per-tick signal.
Demand either a horizontal 0110 at each hop or an unchanged
editable bit all along the flight. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Rail
open Latch.Duo.East.Blank (bar)
set_option Elab.async false

def Clear (x : Row) (a : Int) (d : Nat) := ∀j,a-2*↑d≤j → j<a → x j=false
def Guide (x : Row) (a : Int) (d : Nat) :=
  (∀m≤d,run x m (a-↑m)=true) ∧ ∀m<d,run x m (a-↑m-1)=false
def Packet (x : Row) (a : Int) (d : Nat) :=
  ∀m≤d,bar x m (a-↑m)=[false,true,true,false]

variable {x y : Row} {a : Int} {d : Nat}

theorem clearance (h : Guide x a d) : Clear x a d := by
  induction d generalizing x a with
  | zero => intro j l r;omega
  | succ d ih =>
    have z : x (a-1)=false := by simpa [run] using h.2 0 (by omega)
    have g : x a=true := by simpa [run] using h.1 0 (by omega)
    have z₂ : x (a-2)=false := by
      have e := h.1 1 (by omega)
      change Rule30.step x (a-1)=true at e
      rw [Rule30.step,localRule,Int.sub_add_cancel,g,Bool.or_true,Bool.xor_true,
        show a-1-1=a-2 by omega] at e
      simpa using e
    have f : Guide (Rule30.step x) (a-1) d := by
      constructor
      · intro m l
        have u := h.1 (m+1) (by omega)
        rw [Nat.add_comm,run_add,show a-↑(1+m:Nat)=a-1-↑m by omega] at u
        exact u
      intro m l
      have u := h.2 (m+1) (by omega)
      rw [Nat.add_comm,run_add,show a-↑(1+m:Nat)=a-1-↑m by omega] at u
      exact u
    have w := ih f
    have e (k : Nat) : ∀j,a-2*↑(d+1:Nat)≤j → a-2-↑k≤j → j<a → x j=false := by
      induction k with
      | zero =>
        intro j _ l r
        rcases (show j=a-1 ∨ j=a-2 by omega) with f|f <;> rw [f] <;> assumption
      | succ k e =>
        intro j l r u
        by_cases m : a-2-↑k≤j
        · exact e _ l m u
        have p := w (j+1) (by omega) (by omega)
        rw [Rule30.step,localRule,Int.add_sub_cancel,e (j+1) (by omega) (by omega) (by omega),
          e (j+1+1) (by omega) (by omega) (by omega)] at p
        simpa using p
    exact fun j l r => e (2*d) j l (by omega) r

theorem packet (f : Packet x a d) : Guide x a d := by
  unfold Packet bar at f
  simp only [List.cons.injEq] at f
  exact ⟨fun m l => (f m l).2.1,fun m l => (f m (by omega)).1⟩

theorem paired (e : ∀j<a,x j=y j)
    (hi : ∀m≤d,run x m (a-↑m)=true)
    (lo : ∀m≤d,run y m (a-↑m)=false) : Clear x a d := by
  apply clearance
  refine ⟨hi,?_⟩
  intro m l
  have west (j : Int) (b : j<a-↑m) : run x m j=run y m j :=
    light_cone (fun _ _ g => e _ (by omega))
  have p := hi (m+1) l
  have q := lo (m+1) l
  rw [run,Rule30.step,show a-↑(m+1:Nat)=a-↑m-1 by omega,Int.sub_add_cancel,
    hi m (by omega)] at p
  rw [run,Rule30.step,show a-↑(m+1:Nat)=a-↑m-1 by omega,Int.sub_add_cancel,
    lo m (by omega),←west _ (by omega),←west (a-↑m-1) (by omega)] at q
  exact (show ∀u v : Bool,localRule u v true=true → localRule u v false=false →
    v=false by decide) _ _ p q

theorem editable (x : Row) (a : Int) (d : Nat) :
    Clear x a d ↔ ∀y : Row,(∀j<a,x j=y j) → ∀m≤d,run y m (a-↑m)=y a := by
  constructor
  · intro h y e m l
    exact (Latch.Duo.East.Blank.carry (y:=y) (a:=a) (d:=d)
      (fun j b g => (e j g).symm.trans (h j (by omega) g)) m l).1
  intro h
  let edit (b : Bool) : Row := fun j => if j=a then b else x j
  have f (b : Bool) (j : Int) (l : j<a) : x j=edit b j := (if_neg (by omega)).symm
  have c := paired (x:=edit true) (y:=edit false) (a:=a) (d:=d)
    (fun j l => (f true j l).symm.trans (f false j l))
    (by simpa [edit] using h (edit true) (f true))
    (by simpa [edit] using h (edit false) (f false))
  exact fun j l r => (f true j r).trans (c j l r)

end Rule30.DoubleRelay.Bobbin.Track.Post.Rail
