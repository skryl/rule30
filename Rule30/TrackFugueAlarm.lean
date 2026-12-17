import Rule30.TrackFugueGuard
import Rule30.TrackFugueRefresh

/-! A fixed detector covering both final blank X rails of the
terminal control. The 30-cell suffix by itself already separates
the control from all live inputs. The full pattern also tests a
site directly downstream from the consumed X and Y highs. -/
namespace Rule30.TrackFugue
open HiddenTile.Ivy.Fifo (Word)
open Packet
set_option Elab.async false
set_option maxRecDepth 4200
set_option maxHeartbeats 4000000

def target := both (some true) none 954 >>> 159
def alarm := stamped 219 target 1113 (by decide)

theorem subpattern {x : Row} (h : alarm.fires x) : flag.fires x := by
  have d := stamped_iff.mp h
  have t := (compare (i:=189) (n:=30) (b:=mark) d (by decide)).mpr (by decide +kernel)
  exact stamped_iff.mpr t

theorem together (f : Field) (t : Nat) (i : Int) :
    Has (run (plane f) t) (origin i t) 460 (both (f i) (f (i+1)) t) := by
  have h := block f t (i+1)
  rw [show origin (i+1) t=origin i t+↑(230:Nat) by unfold origin;omega] at h
  exact (block f t i).append h

def here (t : Nat) := (1302-(↑t:Int))/230
def shiftBy (t : Nat) := ((1302-(↑t:Int))%230).toNat

theorem station (w : Word) (t : Nat) :
    flag.fires (run (code.row w) t) ↔
      agree 30 (both (field w (here t)) (field w (here t+1)) t >>> shiftBy t) mark=true := by
  rw [placed]
  have r := compare (i:=shiftBy t) (n:=30) (b:=mark) (together (field w) t (here t))
    (by unfold shiftBy;omega)
  rw [show origin (here t) t+↑(shiftBy t)=1302 by unfold origin here shiftBy;omega] at r
  exact stamped_iff.trans r

private theorem covered (w : Word) (i : Int) (h : i<↑w.length) :
    ∃a : Bool,field w i=some a := by
  unfold field
  by_cases g : i<0
  · exact ⟨false,if_pos g⟩
  rw [if_neg g,List.getElem?_eq_getElem (by omega)]
  exact ⟨_,rfl⟩

theorem quiet (w : Word) (t : Nat) (l : here t+1<↑w.length) :
    ¬flag.fires (run (code.row w) t) := by
  rw [station]
  obtain ⟨a,ha⟩ := covered w (here t) (by omega)
  obtain ⟨b,hb⟩ := covered w (here t+1) l
  rw [ha,hb,missing _ _ _ _ (by unfold shiftBy;omega)]
  exact Bool.false_ne_true

private theorem test : ∀t : Fin 1303,
    agree 30 (both (if here t.val=0 then some true else none) none t.val >>> shiftBy t.val) mark=
      decide (t.val=954) := by decide +kernel

theorem rare (t : Nat) : flag.fires (run (install.row [true]) t) ↔ t=954 := by
  change flag.fires (run (code.row [true]) t) ↔ _
  by_cases l : t<1303
  · have g : 0≤here t := by unfold here;omega
    have h : field [true] (here t)=if here t=0 then some true else none := by
      by_cases r : here t=0
      · rw [r,if_pos rfl];rfl
      rw [if_neg r,field,if_neg (by omega),List.getElem?_eq_none (by simp;omega)]
    have j : field [true] (here t+1)=none := by
      rw [field,if_neg (by omega),List.getElem?_eq_none (by simp;omega)]
    rw [station,h,j,test ⟨t,l⟩,decide_eq_true_eq]
  exact iff_of_false (quiet _ t (by simp only [List.length_singleton,here];omega)) (by omega)

theorem hit : alarm.fires (run (install.row [true]) 954) := by
  change alarm.fires (run (code.row [true]) _)
  rw [placed]
  have h := together (field [true]) 954 0
  exact stamped_iff.mpr ((compare (i:=159) (n:=219) (b:=target) h (by decide)).mpr (by decide +kernel))

theorem unique (t : Nat) : alarm.fires (run (install.row [true]) t) ↔ t=954 := by
  exact ⟨fun h => (rare t).mp (subpattern h),fun e => e.symm ▸ hit⟩

theorem silent (w : Word) (l : w≠[]) (t : Nat) :
    ¬alarm.fires (run (install.row (letters w)) t) := by
  rw [ready]
  intro h
  apply quiet _ _ _ (subpattern h)
  rw [span]
  have g : 1≤w.length := by cases w <;> simp_all
  unfold here;omega

theorem interrupt (d : Nat) (l : d≤954) :
    let x := install.row [true]
    let y := alter (run x d) (159+d)
    ¬alarm.fires (run y (954-d)) ∧
    ∀j>1113,run y (954-d) j=run x 954 j := by
  let x := install.row [true]
  have q := east_of (run x d) (159+d) (954-d)
  rw [←run_add,Nat.add_sub_of_le l,show (159:Int)+↑d+↑(954-d:Nat)=1113 by omega] at q
  refine ⟨fun h => q.1 ?_,q.2⟩
  have a := stamped_iff.mp h 0 (by decide)
  have b := stamped_iff.mp hit 0 (by decide)
  exact a.symm.trans b

end Rule30.TrackFugue
