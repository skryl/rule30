import Rule30.DoubleRelayBobbinTrackQuietSpareEdit

/-! A partial state at an even time determines the complete later
receiver. Only the first branch of the proof mentions preimages,
to apply the existing sender theorem to a run with an intervention. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Quick.Seven.Library Solo
set_option Elab.async false

def ray (m n i : Nat) := entry m n+↑(2*i:Nat)
def against (m n i : Nat) := place m n-↑(2*i:Nat)

structure Current (x : Row) (m n i : Nat) (b : Bool) : Prop where
  bound : i≤m
  upper : Slot x (ray m n i) (m-i) b
  west : ∀j : Int,j<0 → x (ray m n i+j)=atRay (plate m n) (entry m n) (2*i) j

variable {x : Row} {m n i : Nat} {b : Bool}

theorem Current.lower (h : Current x m n i b) (s : Nat) (l : s≤duration (m-i))
    (j : Int) (lt : j<0) :
    atRay x (ray m n i) s j=atRay (plate m n) (entry m n) (2*i+s) j := by
  have a := h.bound
  induction s generalizing j with
  | zero => simpa [atRay,run] using h.west _ lt
  | succ s ih =>
    have d := h.upper.aperture s (by omega)
    have w := guard m n (2*i+s) (by unfold duration at *;omega)
    rw [next s,←Nat.add_assoc,next (x:=plate m n) (2*i+s),ih (by omega) j lt]
    rcases (show j= -1 ∨ j= -2 ∨ j< -2 by omega) with rfl|rfl|v
    · rw [show (-1:Int)+1=0 by decide,show (-1:Int)+2=1 by decide,
        localRule,localRule,d.1,pin _ _ _ 0 (by decide)]
      simp
    · rw [show (-2:Int)+1= -1 by decide,show (-2:Int)+2=0 by decide,
        ih (by omega) _ (by decide),w,pin _ _ _ 0 (by decide)]
      by_cases g : s%2=0
      · rw [d.2 g];rfl
      rw [decide_eq_true (show (2*i+s)%2=1 by omega)]
      simp [localRule]
    rw [ih (by omega) _ (by omega),ih (by omega) _ (by omega)]

theorem Current.placement (h : Current x m n i b)
    {z : Row} {r : Int} (tail : ∀j>r,x j=run z (2*i) j) :
    ∃y : Row,run (Gate.stage (duration m) n y) (2*i)=x ∧
      run y (duration m) (port m n)= !pulse x (ray m n i) (m-i) b := by
  let y := Steer.Back.repair z (2*i) r x
  have e : run y (2*i)=x := (Steer.Back.restore tail).1
  have t := h.bound
  have q : 2*i+duration (m-i)=duration m := by unfold duration;omega
  have p : ray m n i+↑(duration (m-i))=port m n := by
    unfold ray entry Gate.entry port
    omega
  have f : run y (duration m)=run x (duration (m-i)) := by rw [←q,run_add,e]
  have d : run (Gate.stage (duration m) n y) (duration m)=run y (duration m) := by
    rw [Gate.restore]
    funext j
    by_cases l : j<port m n
    · have u := h.lower (duration (m-i)) (Nat.le_refl _) (j-port m n) (by omega)
      rw [q,atRay,atRay,p,show port m n+(j-port m n)=j by omega,
        show entry m n+↑(duration m)+(j-port m n)=j by unfold entry port Gate.entry;omega,
        plate,Gate.restore] at u
      change j<Gate.port (duration m) n at l
      rw [f,u,Gate.dock,Gate.dock,if_pos l,if_pos l]
    exact Gate.fixed _ _ _ _ (by unfold port at l;omega)
  refine ⟨y,?_,?_⟩
  · apply Classical.byContradiction
    intro ne
    have hq : run (run (Gate.stage (duration m) n y) (2*i)) (duration (m-i))=
        run x (duration (m-i)) := by rw [←run_add,q,d,f]
    apply run_ne_of_bounded (r:=ray m n i) ne _ _ hq
    intro j l
    rw [Gate.rays _ _ _ _ _ (by unfold ray entry at l;omega),e]
  have a := h.upper.result
  rwa [f,←p,←Int.add_zero (ray m n i+↑(duration (m-i)))]

def link (i : Nat) (x : Row) (s : Nat) :=
  if s<2*i then Welcome.field s 73 else run x (s-2*i) 73

theorem Current.view (h : Current x m n i b)
    {z : Row} {r : Int} (tail : ∀j>r,x j=run z (2*i) j) :
    ∃y : Row,link i x=Welcome.line y ∧ Output y m n (pulse x (ray m n i) (m-i) b) ∧
      run y (2*i)=x := by
  obtain ⟨y,d,g⟩ := h.placement tail
  have c : link i x=Welcome.line (Gate.stage (duration m) n y) := by
    funext s
    rw [link]
    split
    next l =>
      exact (Welcome.before _ _ _ _ (by have a := h.bound;unfold duration;omega)).symm
    next l => rw [←d,←run_add,Nat.add_sub_of_le (by omega)];rfl
  obtain ⟨e,p,q⟩ := (Welcome.selected y (duration m) n).2.2
  unfold port at g
  rw [g,Bool.not_eq_false'] at e
  exact ⟨_,c,⟨e,fun a => p (e.mpr a),fun k => q (fun f => Bool.false_ne_true (k.symm.trans (e.mp f)))⟩,d⟩

theorem Current.receiver (h : Current x m n i b)
    {z : Row} {r : Int} (tail : ∀j>r,x j=run z (2*i) j) :
    (∃s,Welcome.five (link i x) s) ↔ pulse x (ray m n i) (m-i) b=true := by
  obtain ⟨y,c,e,_⟩ := h.view tail
  rw [c]
  exact e.1

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare
