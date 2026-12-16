import Rule30.DoubleRelayBobbinTrackRetrySparseSingleEarly
import Rule30.DoubleRelayBobbinTrackRetrySparseEdit

/-! The one-integer state gives the observation address as well as
the data registers. After the initial input it suffices to try the
low residue first. On a real trace the trial is always empty and
the same pair can be interpreted with the full phase. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse.Single
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column column)
set_option Elab.async false

variable (p : CTS.Program) (g : Nat) (w : Word)
local notation "Q" => Queue.panel p
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" => trace g X

theorem ready (n : Nat) : Sparse.Ready p w n (reg p g F n) := by
  rw [←physical]
  exact Sparse.ready p g w n

theorem reached (n : Nat) (h : n≤w.length) : ∃f,reg p g F n=.before f := by
  induction n with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    obtain ⟨f,y⟩ := ih (by omega)
    have t := ready p g w n
    rw [y,Sparse.Ready] at t
    have a : trit p g n (pair p g n F) f.base=(w.drop n).head? := by
      rw [literal,←physical]
      exact original p w t g
    have b : (w.drop n).head?≠none := by
      rw [Ne,List.head?_eq_none_iff,List.drop_eq_nil_iff]
      omega
    rw [reg,y,Sparse.turn,a]
    cases y1 : (w.drop n).head? with
    | none => contradiction
    | some v => exact ⟨_,rfl⟩

def record (n : Nat) := save p n (reg p g F n)

theorem early_at {n : Nat} (l : n≤w.length) :
    ∃f,Live p w n f ∧ reg p g F n=.before f ∧ record p g w n=credit p n f := by
  obtain ⟨f,y⟩ := reached p g w n l
  have t := ready p g w n
  rw [y,Sparse.Ready] at t
  exact ⟨f,t,y,by rw [record,y,save]⟩

theorem late_at {n : Nat} (l : w.length<n) :
    record p g w n=cursor p (actual p w n) := by
  rw [record,after_input g p n w l,save]

theorem unpack (n : Nat) :
    address (record p g w n)=n ∧ load p (record p g w n)=reg p g F n ∧
    (passed (record p g w n)=true ↔ w.length<n) := by
  by_cases l : n≤w.length
  · obtain ⟨f,u,b,z⟩ := early_at p g w l
    rw [z,b,load,early_mode u,early_address u,early_eq u]
    simp [Nat.not_lt_of_ge l]
  have r : w.length<n := by omega
  rw [late_at p g w r,after_input g p n w r,load,late_mode p w n r,
    late_address p w n (Nat.le_of_lt r),late_eq p w n (Nat.le_of_lt r)]
  simp [r]

theorem convert (n t : Nat) : specialize p n (early p n t)=late p n t := by
  simp only [specialize,early,late,←Nat.mul_add,Nat.mod_add_div]

theorem blank {n : Nat} (l : w.length≤n) :
    let t := cursor p (actual p w n)
    trit p g n (pair p g n F) (early p n t).base=none := by
  intro t
  have e := (parts (layout_late p w n l)).2
  have c : Queue.launch 0 w+(early p n t).base/(Q).P=Queue.launch (3*n) [] := by
    rw [early,Queue.formula,Queue.formula,Queue.body,Nat.pow_zero,Nat.one_mul,
      Nat.mul_div_cancel_left _ (show 0<(Q).P from (Q).e.positive (Q).i)]
    unfold t
    omega
  rw [literal,←physical,Queue.encoded,Queue.install,Queue.Panel.deck,atSite_correct p g c]
  rfl

def provisional (n t : Nat) (b : Bool × Bool) :=
  let z := Sparse.turn p g n b (.before (early p n t))
  (z.1,save p (n+1) z.2)

theorem equivalent (n : Nat) :
    let t := record p g w n
    let b := pair p g n F
    provisional p g n t b=turn p g t b := by
  dsimp only [turn,provisional]
  rw [(unpack p g w n).1,(unpack p g w n).2.1]
  by_cases l : n≤w.length
  · obtain ⟨f,h,u,y⟩ := early_at p g w l
    rw [y,early_eq h,u]
  have r : w.length<n := by omega
  rw [late_at p g w r,after_input g p n w r,Sparse.turn,Sparse.turn,
    blank p g w (Nat.le_of_lt r)]
  dsimp only
  rw [convert,late_eq p w n (Nat.le_of_lt r)]

theorem transition (n : Nat) :
    let t := record p g w n
    let b := pair p g (address t) F
    turn p g t b=((tape p w n).head?,record p g w (n+1)) := by
  dsimp only [turn]
  rw [(unpack p g w n).1,(unpack p g w n).2.1,←read_raw p g w n]
  rfl

end Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse.Single
