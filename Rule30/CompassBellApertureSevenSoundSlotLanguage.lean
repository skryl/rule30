import Rule30.CompassBellApertureSevenSoundSlotSim

/-! No regular separator, including after restriction to
any prescribed positive multiple of the block length. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Transfer
open Rotor.Front.Pair.Compass.Ring.Peak.Color (Count regular)
open SparseTag (Bits)
open SparseTag.Strike (D)

def sample (n : Nat) : Data where
  n := n
  left := List.replicate (n+1) true
  right := List.replicate (n+1) false
  lw := List.length_replicate
  rw := List.length_replicate
  active := by simp [copies]

def form (k l : Nat) :=
  runOf k true++runOf l false++SparseTag.frame D++
    runOf k false++runOf l true++SparseTag.frame none

theorem visible (n : Nat) :
    (sample n).raw (n+1) true=form (3*(n+1)) (n+1) ∧
    (sample n).raw (n+1) false=form (2*(n+1)) (2*(n+1)) := by
  simp only [Data.raw,Data.bits,Data.block,input,sample,negate,List.map_append,
    List.map_replicate,join,Data.m,Nat.sub_self,List.replicate_zero,
    show slots []=[] from rfl,List.append_nil,Bool.not_true,Bool.not_false,form]
  simp only [show 3*(n+1)=2*(n+1)+(n+1) by omega,
    show 2*(n+1)=n+1+(n+1) by omega,←addRun (n+1) (n+1),←addRun (n+1+(n+1)) (n+1),List.append_assoc]
  constructor <;> rfl

variable {S : Type} (s : Count S) (step : S → Bool → S)

private theorem repeated (x : S) (v : Bits) (b : Bool) :
    v.foldl (fun y _ => (unit b).foldl step y) x=(runOf v.length b).foldl step x := by
  induction v generalizing x with
  | nil => rfl
  | cons a v ih =>
    rw [List.foldl_cons,List.length_cons,show runOf (v.length+1) b=unit b++runOf v.length b from rfl,
      List.foldl_append,ih]

include s in
theorem stable (x : S) (b : Bool) :
    ∃k : Nat,0<k ∧ ∀m : Nat,0<m → k∣m → (runOf m b).foldl step x=(runOf k b).foldl step x := by
  obtain ⟨u,h,r⟩ := SparseTag.Ratio.multiples s (fun y _ => (unit b).foldl step y) x
  refine ⟨14*u,by omega,?_⟩
  rintro _ p ⟨m,rfl⟩
  have g := r m (by cases m <;> simp_all)
  rw [SparseTag.Ratio.flow,SparseTag.Ratio.flow,repeated step,repeated step,
    SparseTag.Lift.widthIn,SparseTag.Lift.widthIn,SparseTag.Depth.count,
    SparseTag.Depth.count,←Nat.mul_assoc] at g
  exact g

include s in
theorem collision (x : S) (d : Nat) (h : 0<d) :
    ∃n,d∣n+1 ∧ ((sample n).raw (n+1) true).foldl step x=
      ((sample n).raw (n+1) false).foldl step x := by
  obtain ⟨u,l,a⟩ := stable s step x true
  let y := (runOf u true).foldl step x
  obtain ⟨v,k,b⟩ := stable s step y false
  let z := (SparseTag.frame D).foldl step ((runOf v false).foldl step y)
  obtain ⟨w,t,c⟩ := stable s step z false
  let f := (runOf w false).foldl step z
  obtain ⟨g,r,e⟩ := stable s step f true
  let m := u*v*w*g*d
  have hm : 0<m := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos l k) t) r) h
  have hu : u∣m := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd
    (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ _) _) _) _
  have hv : v∣m := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd
    (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _) _) _
  have hw : w∣m := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _) _
  have hg : g∣m := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _
  refine ⟨m-1,by rw [Nat.sub_add_cancel hm];exact Nat.dvd_mul_left _ _,?_⟩
  rw [(visible _).1,(visible _).2,Nat.sub_add_cancel hm]
  simp only [form,List.foldl_append]
  rw [a (3*m) (by omega) (Nat.dvd_mul_left_of_dvd hu _),
      a (2*m) (by omega) (Nat.dvd_mul_left_of_dvd hu _)]
  dsimp [f,z,y] at b c e
  rw [b m hm hv,b (2*m) (by omega) (Nat.dvd_mul_left_of_dvd hv _)]
  rw [c (3*m) (by omega) (Nat.dvd_mul_left_of_dvd hw _),
      c (2*m) (by omega) (Nat.dvd_mul_left_of_dvd hw _)]
  rw [e m hm hg,e (2*m) (by omega) (Nat.dvd_mul_left_of_dvd hg _)]

theorem nonregular {L : Bits → Prop} (d : Nat) (hd : 0<d)
    (h : ∀a : Data,d∣a.m → ∀p≤a.m,∀b,L (a.raw p b) ↔
      Two.alarm.eventually (code.row (a.raw p b))) : ¬regular L := by
  rintro ⟨S,⟨c⟩,x,op,flag,ok⟩
  obtain ⟨n,l,u⟩ := collision c op x d hd
  have g (b : Bool) := (h (sample n) l _ (Nat.le_refl _) b).trans
    ((sample n).correct _ (Nat.le_refl _) b).2
  have a := (ok _).mpr ((g true).mpr rfl)
  change flag (((sample n).raw (n+1) true).foldl op x)=true at a
  rw [u] at a
  exact Bool.false_ne_true ((g false).mp ((ok _).mp a))

end Rule30.Watched.Control.Seven.Edge.Sound.Transfer
