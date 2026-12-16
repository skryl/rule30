import Rule30.QueueVetoRekeyKey

/-! A prefix of retained rays suffices for the actual reader through
a command at that rank. Deeper writes may happen before this read.
They still use their own physical mask cells. -/
namespace Rule30.QueueVeto.Rekey
open Penta.Veil
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

variable {p : CTS.Program} {w : Word} {q : Panel} {m s K k : Nat} {y : Row} {M : Key}

theorem advanceKey (p : CTS.Program) (h : Past.Retains q (q.stream s) y K)
    (g : Agrees q m s K M) (b : k≤K) (d : Bool) (v : Word)
    (l : m≤k+(d::v).length) (a : k<m → mask q m s k=d) :
    ∃N, Agrees q m s K N ∧ advance p q y (face m k M (d::v))=
      face m (k+1) N (v++issue p k d) := by
  let N := patch M q y m (k+1+v.length) (issue p k d).length
  have t : k+(d::v).length=k+1+v.length := by simp;omega
  obtain ⟨c,u,o⟩ := parse m k M (d::v) l
  refine ⟨N,extend h g (by omega),?_⟩
  rw [advance]
  simp only [write,c,u,o,read h g b d v l a,front_digit m k M d v l,pop_cost]
  rw [t,append_cost _ _ _ _ _ (by omega),append M]
  exact congrArg (· + _) (preserve M q y m (k+1) _ v)

variable (known : Loaded q w s) (kept : Past.Retains q (q.stream s) y K)
include known kept

theorem schedule (l : k≤K) (active : ∀i<k,line p w i≠[]) :
    ∃ M, Agrees q w.length s K M ∧
      opening p q y w.length k=face w.length k M (line p w k) := by
  induction k with
  | zero => exact ⟨mask q w.length s,fun _ _ => rfl,(begin_at _ _).symm⟩
  | succ k ih =>
    obtain ⟨M,g,r⟩ := ih (by omega) (fun i b => active i (by omega))
    have z := (certified p q w known k (fun i b => active i (by omega))).1
    obtain ⟨d,v,a⟩ := List.exists_cons_of_ne_nil (active k (by omega))
    rw [a] at z r
    rw [update p w k d v a,opening,r]
    exact advanceKey p kept g (by omega) d v z.1 z.head

theorem dimensions (l : k≤K) (active : ∀i<k,line p w i≠[]) :
    let t := opening p q y w.length k
    cursor t=k ∧ width t=k+(line p w k).length ∧ origin t=w.length ∧ t<8^(width t) := by
  obtain ⟨M,_,a⟩ := schedule known kept l active
  have g := (certified p q w known k active).1.1
  obtain ⟨b,c,d⟩ := parse w.length k M _ g
  dsimp only
  rw [a,b,c,d]
  exact ⟨rfl,rfl,rfl,small ..⟩

theorem literal (l : k≤K) (active : line p w k≠[]) :
    head q y (opening p q y w.length k)=(line p w k).head?.getD false := by
  have past := earlier_live p w k active
  obtain ⟨M,h,r⟩ := schedule known kept l past
  have z := (certified p q w known k past).1
  obtain ⟨d,v,a⟩ := List.exists_cons_of_ne_nil active
  rw [a] at z
  rw [r,a]
  exact read kept h l _ _ z.1 z.head

theorem chronological (l : k≤K) (active : line p w k≠[]) :
    let t := opening p q y w.length k
    let r := opening p q y w.length (k+1)
    t<readAt t ∧ readAt t≤r ∧
      (0<(write p q y t).length →
        readAt t<due (origin t) (width t) (write p q y t).length ∧
        due (origin t) (width t) (write p q y t).length<r) := by
  have past := earlier_live p w k active
  obtain ⟨a,b,c,d⟩ := dimensions known kept l past
  have z := (certified p q w known k past).1.1
  have f := List.length_pos_iff.mpr active
  exact times p q y _ (by rw [c,b];exact z) (by rw [a,b];omega) d

end Rule30.QueueVeto.Rekey
