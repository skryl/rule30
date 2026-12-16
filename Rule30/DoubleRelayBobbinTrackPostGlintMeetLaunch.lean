import Rule30.DoubleRelayBobbinTrackPostGlintMeetWest
import Rule30.DoubleRelayBobbinTrackPostGlintMeetFlight

/-! The generated AND chooses between two westward lanes. Both
results are permanent. One diagnostic edit interchanges them. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Meet
open Rule30.Double
set_option Elab.async false

structure Layout (T p : Nat) : Prop where
  long : 4≤T
  even : T%2=0
  place : p%28=0
  wide : 21*T+9<p

def set (x : Row) (p : Nat) (u : Bool) : Row :=
  fun j => if j=p then u else x j

def after (T p : Nat) (a b u : Bool) := set (run (seed T p a b) T) p u
def due (p : Nat) (u : Bool) := p-9+7*u.toNat

/-- Low eight collision bits suffice. The rest of the suffix can
be replaced arbitrarily at the moment of collision. -/
structure Arrived (x : Row) (p : Nat) (a b : Bool) : Prop where
  west : ∀j : Int,j<p → x j=base j
  here : ∀i : Nat,i<8 → x (↑p+↑i)=(result a b).testBit i

variable {x : Row} {T p : Nat} {a b : Bool}

theorem arrives (h : Layout T p) (a b : Bool) :
    Arrived (run (seed T p a b) T) p a b :=
  ⟨meetWest T p a b,meetEast p a b h.long h.even⟩

private theorem sweep {v t n : Nat} {q : Int}
    (e : ∀i : Nat,i<n+2*t → x (q+i)=v.testBit i) :
    ∀i : Nat,i<n → run x t (q+t+i)=(power t v).testBit i := by
  induction t generalizing q x v with
  | zero => simpa [run,power] using e
  | succ t ih =>
    intro i b
    rw [show t+1=1+t by omega,run_add,show q+↑(1+t:Nat)=q+1+↑t by omega,
      show 1+t=t+1 by omega,power]
    apply ih _ _ b
    intro j u
    change Rule30.step x _=_
    rw [Rule30.step,show q+1+↑j-1=q+↑j by omega,show q+1+↑j=q+↑(j+1:Nat) by omega,
      show q+↑(j+1:Nat)+1=q+↑(j+2:Nat) by omega,e _ (by omega),e _ (by omega),
      e _ (by omega),H,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
      Nat.testBit_shiftRight,Nat.add_comm 1 j,Nat.add_comm 2 j]
    rfl

private def stamp (a b : Bool) := 0x062d + ((result a b ||| 1) <<< 16)

private theorem packed (h : Arrived x p a b) (e : p%28=0) (i : Nat) (l : i<24) :
    set x p true (↑p-16+↑i)=(stamp a b).testBit i := by
  have f : ∀a b : Bool,∀i : Fin 16, base (i.val-16)=(stamp a b).testBit i.val := by
    decide +kernel
  have g : ∀a b : Bool,∀i : Fin 8,
      (if i.val=0 then true else (result a b).testBit i.val)=(stamp a b).testBit (16+i.val) := by
    decide +kernel
  by_cases u : i<16
  · rw [set,if_neg (by omega),h.west _ (by omega),same (j:=(i:Int)-16) (by omega)]
    exact f a b ⟨i,u⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt u)
  rw [set,show (↑p-16+↑(16+j:Nat):Int)=↑p+↑j by omega,h.here j (by omega)]
  simp only [show (↑p+↑j:Int)=↑p ↔ j=0 by omega]
  exact g a b ⟨j,by omega⟩

private theorem arrive8 (h : Arrived x p a b) (e : p%28=0)
    (j : Int) (l : ↑p-8≤j) (r : j<p) :
    (run (set x p true) 8 j≠tide 8 j ↔ j=↑p-1) := by
  have f : ∀a b : Bool,∀i : Fin 8,
      ((power 8 (stamp a b)).testBit i.val≠base (i.val-8-6*8) ↔ i.val=7) := by
    decide +kernel
  let i : Fin 8 := ⟨(j-(↑p-8)).toNat,by omega⟩
  have z : (i.val : Int)=j-(↑p-8) := by unfold i;dsimp;omega
  have v := sweep (t:=8) (n:=8) (packed h e) i.val i.isLt
  rw [show (↑p-16+↑(8:Nat)+↑i.val:Int)=j by omega] at v
  rw [v,tide,same (j:=i.val-8-6*8) (by omega),f]
  omega

theorem untouched (h : Arrived x p a b) (u : Bool) (t : Nat)
    (j : Int) (l : j+↑t<p) : run (set x p u) t j=tide t j := by
  have v := control 0 t
  have z : base=tide 0 := by funext i;simp [tide]
  rw [Nat.zero_add,←z] at v
  rw [←v]
  apply light_cone
  intro i _ g
  rw [set,if_neg (by omega),h.west _ (by omega)]

theorem contact (h : Arrived x p a b) (e : p%28=0) (wide : 17<p) (u : Bool) :
    Contact (set x p u) (due p u) (8*u.toNat) := by
  cases u
  · change Contact (set x p false) (p-9) 0
    refine ⟨by omega,by omega,?_⟩
    rw [Edge,show front (p-9) 0=p by unfold front;omega]
    constructor
    · intro j l
      exact untouched h false 0 _ (by omega)
    rw [run,set,if_pos rfl,tide,same (j:=0) (by omega)]
    decide
  change Contact (set x p true) (p-9+7) 8
  refine ⟨by omega,by omega,?_⟩
  rw [Edge,show front (p-9+7) 8=↑p-1 by unfold front;omega]
  constructor
  · intro j l
    by_cases g : j<↑p-8
    · exact untouched h true 8 j (by omega)
    exact Classical.byContradiction fun ne => (show j≠↑p-1 by omega)
      ((arrive8 h e j (by omega) (by omega)).mp ne)
  exact (arrive8 h e _ (by omega) (by omega)).mpr rfl

end Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Meet
