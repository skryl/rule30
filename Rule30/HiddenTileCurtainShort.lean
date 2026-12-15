import Rule30.HiddenTileCurtainWitness

/-!
The first thirteen padding choices for a four-bit comparison
are short. The check depends on no data or threshold bits.
-/
namespace Rule30.HiddenTile.Curtain.Decoy
open Pace (Piece)
open Pace.Piece
open Restart (gap edge)
set_option exponentiation.threshold 1024

def shorts (n : Nat) := List.replicate n short

theorem dimensions (n : Nat) : Pace.width (shorts n)=54*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold shorts at *
    rw [List.replicate_succ,Pace.width,ih,Pace.span]
    omega

theorem location (n : Nat) : lower 7475 (shorts n)=7432-54*↑n := by
  rw [lower,dimensions]
  unfold entry top
  omega

theorem words :
    goal=2^708*0x2ad4+(Balance.image 0 (shorts 14) >>> 48) ∧
      Balance.image 0 (shorts 14) >>> 48<2^708 := by decide +kernel

theorem shows {x : Row} (a : Printed x 7475 (shorts 14)) : Strip x 6730 734 goal := by
  have g := a.1
  rw [←List.append_nil (shorts 14)] at g
  have r := Balance.strip g
  rw [dimensions] at r
  intro i hi
  rw [words.1,Nat.testBit_two_pow_mul_add _ words.2]
  split
  · rename_i l
    rw [Nat.testBit_shiftRight,show (6730:Int)+↑i=entry 7475-↑(54*14:Nat)+↑(48+i) by
      unfold entry top;omega]
    exact r _ (by omega)
  rw [show (6730:Int)+↑i=entry 7475+↑(i-708) by unfold entry top;omega]
  exact a.2 _ (by omega)

theorem copies {α : Type} (n m : Nat) (x : α) :
    List.replicate (n+m) x=List.replicate n x++List.replicate m x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih,List.cons_append]

theorem split (n : Nat) (h : n≤13) :
    shorts 14=(shorts n++[select false])++shorts (13-n) := by
  unfold shorts
  rw [List.append_assoc]
  change List.replicate 14 short=List.replicate n short++
    (short::List.replicate (13-n) short)
  rw [←List.replicate_succ,←copies,show n+(13-n+1)=14 by omega]

theorem safe {x : Row} (a : Track x 7475) (p : Printed (run x (gap 7475)) 7475 (shorts 14)) :
    ¬Warn x 7475 6730 := by
  rintro ⟨t,l,z,k,f⟩
  have r := (recover a (shows p) (by decide) verified).2.1
  unfold site edge at *
  rw [show gap 7475=33733 by decide] at l z k
  exact r t (by omega) (by omega) f

theorem shortChoice (n : Nat) (h : n<13) : pick 7475 (shorts n)=false := by
  let y := model 7475 (copy 7475 (shorts 14))
  have p : Printed (run y (gap 7475)) 7475 (shorts 14) :=
    (printed _ _).congr (reached _ _)
  have tr : Track y 7475 := modeled _ _
  apply Bool.eq_false_iff.mpr
  intro bad
  have g := safe tr p
  rw [split (n+1) h] at p
  have e := valid 7475 (shorts n) false
  have f : shorts n++[select false]=shorts (n+1) := by
    unfold shorts
    exact (copies n 1 short).symm
  have r : Warn (trial 7475 (shorts n) false) 7475 (lower 7475 (shorts n++[select false])) :=
    tested.mp bad
  rw [f] at e r
  obtain ⟨t,l,z,k,b⟩ := transfer (modeled _ _) tr (shared e p.trim) r
  rw [location] at k
  exact g ⟨t,l,z,by omega,b⟩

theorem thirteen (n : Nat) (h : n≤13) : grow 7475 n=List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [grow,ih (by omega)]
    have e : controls (List.replicate n false)=shorts n := by
      rw [controls,List.map_replicate];rfl
    rw [e,shortChoice n h]
    exact (copies n 1 false).symm

theorem longer (n : Nat) : ∃ r, r.length=n ∧
    grow 7475 (13+n)=List.replicate 13 false++r := by
  induction n with
  | zero => exact ⟨[],rfl,by rw [List.append_nil];exact thirteen _ (by decide)⟩
  | succ n ih =>
    obtain ⟨r,l,u⟩ := ih
    rw [←Nat.add_assoc,grow]
    exact ⟨r++[_],by simp [l],by rw [u,List.append_assoc]⟩

theorem firstPads : ∃ b rest, padding 4=(shorts 13++[select b])++rest := by
  obtain ⟨r,l,u⟩ := longer 157
  change ∃ b rest, both (grow 7475 (13+157))=(shorts 13++[select b])++rest
  rw [u]
  cases r with
  | nil => contradiction
  | cons b r =>
    refine ⟨b,controls r++partner (List.replicate 13 false++b::r),?_⟩
    simp only [both,controls,List.map_append,List.map_replicate,List.map_cons,List.append_assoc,
      List.cons_append,List.nil_append]
    rfl

end Rule30.HiddenTile.Curtain.Decoy
