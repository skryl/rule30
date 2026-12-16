import Rule30.DoubleRelayBobbinTrackPostGlintMeetBoard
import Rule30.CenterEdge

/-! Twenty-one carrier bits determine the preceding western cell,
independently of the two input bits farther east. This gives a
linear bound on the stock width and a silent start. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Meet
open Center.Reverse (word invert invert_ok short head)
set_option Elab.async false

private theorem reverse {x : Row} (i z : Int)
    (s : ∀k : Nat,k<21 → Rule30.step x (i+1+↑k)=base (z+1-6+↑k)) : x i=base z := by
  have table : ∀j : Fin 28,∀u : Fin 4,
      invert (word base (j.val+1-6) 21) u.val 21%2=(base j.val).toNat := by
    decide +kernel
  let j : Fin 28 := ⟨(z%28).toNat,by omega⟩
  have a : (j.val : Int)=z%28 := by unfold j;simp;omega
  have eq : word (Rule30.step x) (i+1) 21=word base (j.val+1-6) 21 :=
    Center.words_equal fun k b => (s k b).trans (same (by omega))
  have f := invert_ok x i 21
  rw [eq] at f
  have g := table j ⟨word x (i+↑(21:Nat)) 2,short _ _ 2⟩
  dsimp only at g
  rw [f,head,same (i:=j.val) (j:=z) (by omega)] at g
  cases h : x i <;> cases u : base z <;> simp [h,u] at g ⊢

theorem strip (T p : Nat) (a b : Bool) (t r : Nat) (e : t+r=T)
    (j : Int) (l : j<↑p-21*↑r) :
    run (seed T p a b) t j=base (j+6*↑r) := by
  induction r generalizing t j with
  | zero =>
    rw [show t=T by omega,meetWest _ _ _ _ _ (by omega)]
    simp
  | succ r ih =>
    apply reverse
    intro k bnd
    have h := ih (t+1) (by omega) (j+1+↑k) (by omega)
    rw [run] at h
    rw [h]
    exact same (by omega)

theorem initial (T p : Nat) (a b : Bool) (j : Int) (l : j<↑p-21*↑T) :
    seed T p a b j=tide (13*T) j := by
  have h := strip T p a b 0 T (by omega) j l
  rw [run] at h
  rw [h]
  exact same (by omega)

theorem start (T p : Nat) (a b : Bool) (wide : 21*T+9<p) (t : Nat) (l : t≤T) :
    alarm (seed T p a b) t=false := by
  have f : sample (run (seed T p a b) t)=sample (tide (13*(T-t))) := by
    apply select
    intro j bnd
    rw [strip T p a b t (T-t) (by omega) j (by omega)]
    exact same (by omega)
  rw [alarm,f,waiting]
  rfl

end Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Meet
