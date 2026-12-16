import Rule30.CopperGuardBankSchedule

/-!
For each table use one fixed patch boundary on each side for
all addresses. A reservation based on the last possible tap
bounds all header positions. The exteriors do not depend even
on the size or the table.
-/
namespace Rule30.Copper.GuardBank
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Tower.Sentry.Canal (Lower wall wall_read)

def least (t : Word) := Copper.port (ray t (finish t)) (tick t)-41*↑(links t)
def cells (t : Word) := (↑(span t)-least t+327).toNat
def encoding (t : Word) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := -327
  data w := List.ofFn fun i : Fin (cells t) => start t w (-327+↑i.val)

theorem geometry (t w : Word) :
    (encoding t).start w= -327 ∧ ((encoding t).data w).length=cells t := by
  simp [encoding]

theorem shifted (t w : Word) : Lower (start t w) (-328) 0 := by
  have z := (Coupler.downstream (left t w) (9+13*limit t)).phase (u:=0) (by omega)
  intro i
  rw [start,Copper.place,show station t w+(-328-↑i)=
    west t w-41*↑(9+13*limit t:Nat)-↑i by unfold west station links;omega,z]

private theorem zeroTail (j : Nat) : (⟨[false],by decide⟩ : Period).read j=false := by
  simp [Period.read]

theorem boundSite {t w : Word} (a : w.length<finish t) : least t≤station t w := by
  have z : ray t (finish t)<cut t w :=
    (clock t).decreasing (Nat.succ_lt_succ a)
  unfold least station port Copper.port
  omega

theorem support {t w : Word} (a : w.length<finish t) (i : Int)
    (h : ↑(span t)-least t≤i) : start t w i=false := by
  have z := boundSite a
  rw [start,Copper.place,header _ _ _ (by omega),north _ _ (by omega)]

theorem installed {t w : Word} (a : w.length<finish t) :
    (encoding t).row w=start t w := by
  funext i
  rw [Encoding.row]
  dsimp only [encoding]
  by_cases h : i< -327
  · rw [if_pos h,wall_read]
    have z := shifted t w (-327-i-1).toNat
    rw [show (-328:Int)-↑(-327-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg h]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,show (-327:Int)+↑(i- -327).toNat=i by omega]
  rename_i g
  simp only [List.length_ofFn,cells] at g
  rw [support a i (by omega)]
  exact zeroTail _

variable {t x y : Word} {b : Bool} (e : t=x++b::y)
include e

theorem row : (encoding t).row (input x)=start t (input x) :=
  installed (by rw [size];exact ahead e)

theorem physical (u : Nat) (i : Int) :
    Ruler.frame ((encoding t).row (input x)) u (i-station t (input x))=
      Ruler.frame (seed t (input x)) u i := by
  rw [row e,Ruler.frame,Ruler.frame,start,Copper.translate]
  congr 1
  omega

theorem raw : run ((encoding t).row (input x)) (tick t) (origin t)=b := by
  rw [row e,capture e]

end Rule30.Copper.GuardBank
