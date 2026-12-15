import Rule30.ForwardLoomDrumFall
import Rule30.Simulation

/-! Two alarm words. The 13-site spatial word ends at the consumed
last blank. The 9-tick temporal word occurs on absolute site zero. -/
namespace Rule30.ForwardLoom.Drum
open HiddenTile

def clock (t : Nat) (i : Int) := stock 90 (92+t) (i-↑t)
def note : Detector where
  start := 8
  pattern := [false,true,true,false,true,true,false,true,true,true,true,false,false]
  nonempty := by decide

def song (x : Row) (t : Nat) :=
  ∀ i : Fin 9, run x (t+i.val) 0=(0x144:Nat).testBit i.val

theorem clock_period (t : Nat) (i : Int) : clock (t+1401) i=clock t i := by
  unfold clock stock
  simp only
  rw [show (i-↑(t+1401)-90)%1401=(i-↑t-90)%1401 by omega]
  rw [show (↑(92+(t+1401))+(i-↑(t+1401))-90-(i-↑t-90)%1401-27)%34=
    (↑(92+t)+(i-↑t)-90-(i-↑t-90)%1401-27)%34 by omega]

theorem period (t : Nat) (i : Int) : clock t i=clock (t%1401) i := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases a : t<1401
    · rw [Nat.mod_eq_of_lt a]
    have h := clock_period (t-1401) i
    rw [show t-1401+1401=t by omega] at h
    rw [h,ih _ (by omega),show (t-1401)%1401=t%1401 by omega]

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option Elab.async false

theorem numbers : (0x144:Nat).testBit 8=true ∧
    clock 1300 0=false ∧ clock 1268 20=true ∧
    ∀ i : Fin 8, clock (1292+i.val) 0=(0x144:Nat).testBit i.val := by decide +kernel

theorem noNote : ∀ t : Fin 1401, ¬ note.fires (clock t.val) := by
  unfold Detector.fires note
  decide +kernel

theorem noSong :
    ∀ t : Fin 1401, ¬ ∀ i : Fin 9, clock (t.val+i.val) 0=(0x144:Nat).testBit i.val := by
  decide +kernel

theorem silent {x : Row} {t : Nat} (h : ∀ i≤20, x i=clock t i) : ¬ note.fires x := by
  intro g
  apply noNote ⟨t%1401,by omega⟩
  intro i
  have v : note.start=8 := rfl
  have l : i.val<13 := i.isLt
  exact (period t _).symm.trans ((h _ (by omega)).symm.trans (g i))

theorem marked {x : Row} (h : Strip x (-43) 76 mark) : note.fires x := by
  have v : ∀ i : Fin note.pattern.length,
      mark.testBit (51+i.val)=note.pattern.get i := by decide +kernel
  intro i
  have e : note.start=8 := rfl
  have l : i.val<13 := i.isLt
  rw [show note.start+↑i.val=(-43:Int)+↑(51+i.val) by omega,h _ (by omega)]
  exact v i

theorem heard {x : Row} {t : Nat} (r : t%1401=1292)
    (h : ∀ j, j<t+8 → run x j 0=clock j 0)
    (u : run x (t+8) 0≠clock (t+8) 0) : song x t := by
  intro i
  have a := period (t+i.val) 0
  rw [show (t+i.val)%1401=1292+i.val by omega] at a
  by_cases b : i.val<8
  · rw [h _ (by omega),a]
    exact numbers.2.2.2 ⟨_,b⟩
  rw [show i.val=8 by omega] at a ⊢
  rw [a,numbers.2.1] at u
  rw [numbers.1]
  cases e : run x (t+8) 0 with
  | true => rfl
  | false => exact False.elim (u e)

theorem unheard {x : Row} {t : Nat}
    (h : ∀ j, j≤t+8 → run x j 0=clock j 0) : ¬ song x t := by
  intro g
  apply noSong ⟨t%1401,by omega⟩
  intro i
  have a := period (t+i.val) 0
  have b := period (t%1401+i.val) 0
  rw [show (t%1401+i.val)%1401=(t+i.val)%1401 by omega] at b
  exact b.trans (a.symm.trans ((h _ (by omega)).symm.trans (g i)))

end Rule30.ForwardLoom.Drum
