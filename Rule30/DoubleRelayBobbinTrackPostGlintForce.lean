import Rule30.DoubleRelayBobbinTrackPostGlintRank
import Rule30.ForwardLoomEcho

/-! A long silent interval determines a phase of the unperturbed
carrier and exposes a whole interval to the west of the sensor. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Glint
open Rank
open ForwardLoom.Echo (reading western)
open Center.Reverse (word)
open Center (word_bit)
set_option Elab.async false

theorem Rank.next (x : Row) (t : Nat) : follows (block x t) (block x (t+1)) := by
  have e := Center.Masks.word_next (run x t) (-1) 10
  rw [show (-1:Int)+1=0 by decide] at e
  rw [block,block,run,e,←Center.Reverse.crop (run x t) 0 10]
  exact transitions ⟨word (run x t) 0 11,Center.Reverse.short (run x t) 0 11⟩ (run x t (-1))

def Silent (x : Row) (u v : Nat) := ∀t,u≤t → t≤v → alarm x t=false
variable {x : Row} {u v t k : Nat}

theorem depth (h : Silent x u v) (b : k≤10) (l : u+k≤t) (r : t+k≤v) :
    k+1≤rank (block x t) := by
  induction k generalizing t with
  | zero =>
    apply (Rank.init x t).1
    simpa [alarm,sample,block] using h t (by omega) (by omega)
  | succ k ih =>
    have f := ih (t:=t) (by omega) (by omega) (by omega)
    by_cases a : rank (block x t)<11
    · by_cases z : phase (block x t)=0
      · have l₀ := ih (t:=t-1) (by omega) (by omega) (by omega)
        have v := Rank.next x (t-1)
        rw [Nat.sub_add_cancel (by omega)] at v
        have := v.2.1 (by omega) a z
        omega
      have r₀ := ih (t:=t+1) (by omega) (by omega) (by omega)
      have := (Rank.next x t).1 (by omega) a (by omega)
      omega
    omega

theorem forced (h : Silent x u v) (l : u+10≤t) (r : t+k+10≤v) :
    phase (block x (t+k))=(phase (block x t)+k)%14 := by
  induction k with
  | zero =>
    exact (Nat.mod_eq_of_lt ((Rank.init x t).2 (depth h (Nat.le_refl 10) l r)).1).symm
  | succ k ih =>
    have a := (Rank.next x (t+k)).2.2 (depth h (Nat.le_refl 10) (by omega) (by omega))
      (depth h (Nat.le_refl 10) (by omega) (by omega))
    rw [Nat.add_succ,a,ih (by omega),Nat.mod_add_mod,Nat.add_assoc]

private theorem phases (t : Nat) :
    cycle (t%14)=word (run base t) 0 10 := by
  have c : ∀ i : Fin 14, cycle i.val=word (tide i.val) 0 10 := by decide +kernel
  have z : base=tide 0 := by funext j;simp [tide]
  rw [z,control,Nat.zero_add,time (t:=t%14) (by simp)]
  exact c ⟨_,by omega⟩

theorem exposed (h : Silent x u v) (l : u+10≤t) (r : t+k+10≤v) :
    run x t (-(k:Int))=tide (phase (block x t)) (-(k:Int)) := by
  have eq (j : Nat) (b : j≤k) :
      reading x 0 (t+j)=reading base 0 (phase (block x t)+j) := by
    have a := ((Rank.init x (t+j)).2 (depth h (Nat.le_refl 10) (by omega) (by omega))).2
    rw [forced h l (by omega),phases,block] at a
    have z (i : Nat) := congrArg (fun n : Nat => n.testBit i) a
    have f (i : Nat) (e : i<10) :
        run x (t+j) (0+↑i)=run base (phase (block x t)+j) (0+↑i) := by
      simpa only [word_bit _ _ e] using z i
    exact Prod.ext (f 0 (by decide)) (f 1 (by decide))
  have g := congrArg Prod.fst (western eq)
  have z : base=tide 0 := by funext j;simp [tide]
  simpa only [reading,z,control,Nat.zero_add,Int.zero_sub] using g

end Rule30.DoubleRelay.Bobbin.Track.Post.Glint
