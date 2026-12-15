import Rule30.HiddenTileMastStore

/-! The western period supplies a changing tap at every dyadic
return. We inspect it far enough west that no assumption about
the finite data or the memory state is needed. -/
namespace Rule30.HiddenTile.Mast
open Rotor.Front.Pair.Compass.Queue
open Flare.Retry (input fuel)
open Ruler (frame)

theorem deep {x : Row} (w : West x 0) (t n : Nat) (l : t≤n) :
    run x t (-1-↑n)=west (t%14) n := by
  induction t generalizing n with
  | zero => exact w n
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [run,step,localRule,show (-1:Int)-↑(n+1)-1= -1-↑(n+1+1) by omega,
        show (-1:Int)-↑(n+1)+1= -1-↑n by omega,ih _ (by omega),ih _ (by omega),
        ih _ (by omega),back (n+1) _ (by omega),
        show (t%14+1)%14=(t+1)%14 by omega]
      change ((_ ^^ (west (t%14) (n+1) || west (t%14) n)) ^^ (west (t%14) (n+1) || west (t%14) n))=_
      simp

def residue (i : Fin 14) := ([2,4,8,16,32,64,128,184,256,296,368,456,512,592] : List Nat)[i.val]'i.isLt

def succResidue (i : Fin 14) := ([1, 2, 3, 4, 5, 6, 8, 10, 12, 13, 2, 7, 9, 11] : List (Fin 14))[i.val]'i.isLt

theorem dyadic (j : Nat) : ∃ i : Fin 14,(2*2^j)%728=residue i := by
  induction j with
  | zero => exact ⟨0,rfl⟩
  | succ j ih =>
    obtain ⟨i,h⟩ := ih
    have r := (show ∀ i : Fin 14,residue i*2%728=residue (succResidue i)
      by decide +kernel) i
    refine ⟨succResidue i,?_⟩
    rw [Nat.pow_succ,←Nat.mul_assoc,←r,←h]
    omega

def probeSite (r : Nat) :=
  if west (r%14) 3≠west 0 (3+r) then 3 else 33

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem select : ∀ i : Fin 14,
    west (residue i%14) (probeSite (residue i))≠west 0 (probeSite (residue i)+residue i) := by
  decide +kernel

def depth (t : Nat) := probeSite (t%728)+728*t
def inspect (t : Nat) : Int := -1-↑(depth t)-↑t

theorem periodic {p i k : Nat} (l : 1≤i) (u : 1≤k) (e : i%728=k%728) :
    west p i=west p k := by
  rw [west,west,show i=1+(i-1) by omega,show k=1+(k-1) by omega,
    ←wrapped (i-1),←wrapped (k-1),show (i-1)%728=(k-1)%728 by omega]

theorem changed {x : Row} (h : West x 0) (j : Nat) :
    let t := 2*2^j
    frame x t (inspect t)≠x (inspect t) := by
  let t := 2*2^j
  change frame x t (inspect t)≠x (inspect t)
  obtain ⟨i,u⟩ := dyadic j
  change t%728=residue i at u
  have g : t≤depth t := by unfold depth;omega
  have v : 1≤probeSite (residue i) := by unfold probeSite;split <;> decide
  rw [frame,show inspect t+↑t= -1-↑(depth t) by unfold inspect;omega,
      deep h t _ g,show inspect t= -1-↑(depth t+t) by unfold inspect;omega,h]
  rw [show t%14=residue i%14 by omega]
  rw [periodic (i:=depth t) (k:=probeSite (residue i)) (by unfold depth;rw [u];omega) v
        (by unfold depth;rw [u];omega),
    periodic (i:=depth t+t) (k:=probeSite (residue i)+residue i)
       (by unfold depth;rw [u];omega) (by omega) (by unfold depth;rw [u];omega)]
  exact select i

variable (r a b : Bool)

theorem upper : Fast.Top (start r a b) 45 (fuel a b) := by
  intro i
  rw [start,row,if_neg (by omega),show ((45:Int)+↑i).toNat=45+i by omega,
    ←Nat.testBit_shiftRight]
  rw [show seed r a b>>>45=fuel a b by cases r <;> cases a <;> cases b <;> decide]

def launchClock : Fast.Clock where
  x := start r a b
  P := 2
  d := 80
  E := launch 0 (input a b)
  H := (upper r a b).returns (k:=35) (by cases a <;> cases b <;> decide)
  B j := (80-inspect (2*2^j)).toNat
  L j := by
    have e : inspect (2*2^j)≤0 := by unfold inspect;omega
    rw [show 80-↑(80-inspect (2*2^j)).toNat=inspect (2*2^j) by omega]
    exact changed (row.western _) _

end Rule30.HiddenTile.Mast
