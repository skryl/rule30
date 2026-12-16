import Rule30.CompassQueueFlareDuplexSource

/-!
Sites 20 and 48 alone carry the input. At tick five one change
at site 25 exchanges the first operand on the entire infinite row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duplex
open Mill (Word trace)
open Mill.Socket (bare)
open Packet (Has evolve)
set_option Elab.async false

def board (a b : Bool) : Row := fun j =>
  if j=20 then !a else if j=48 then !b else bare j

def west : Period where
  bits := List.ofFn fun i : Fin 143 => bit (57-↑i.val)
  positive := by rw [List.length_ofFn];decide

def east : Period where
  bits := List.ofFn fun i : Fin 143 => bit (87+↑i.val)
  positive := by rw [List.length_ofFn];decide

def code : Encoding where
  left := west
  right := east
  start _ := 20
  data w := List.ofFn fun i : Fin 29 =>
    board (w[0]?.getD true) (w[2]?.getD true) (20+↑i.val)

def packed (a b : Bool) := 0xb9948797ce216b7969083e8c4e8ef7c8f07373290f2f9c42d6f2d2107d18+
  2^116*(!a).toNat+2^144*(!b).toNat

def raw (a b : Bool) (t : Nat) (j : Int) :=
  (evolve (packed a b) t).testBit ((j+96).toNat-t)

variable {a b : Bool} {t : Nat} {j : Int}

theorem encoded (a b : Bool) : code.row (tape a b)=board a b := by
  funext j
  rw [Encoding.row]
  dsimp only [code]
  split
  · simp only [west,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,board,
      if_neg (show j≠20 by omega),if_neg (show j≠48 by omega),bare]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show 20+↑(j-20).toNat=j by omega];rfl
  rename_i e
  rw [List.length_ofFn] at e
  simp only [east,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,board,
    if_neg (show j≠20 by omega),if_neg (show j≠48 by omega),bare]
  exact same (by omega)

theorem literal (a b : Bool) :
    board (!a) b=Copy.flip (board a b) 20 ∧ board a (!b)=Copy.flip (board a b) 48 := by
  constructor <;> funext j <;> by_cases l : j=20 <;> by_cases r : j=48 <;>
    simp_all [board,Copy.flip]

theorem neutral : board true true=bare := by
  funext j
  rw [board]
  split
  · subst j;decide
  split
  · subst j;decide
  rfl

theorem returns (r : Nat) : run (board true true) (44*r)=board true true := by
  rw [neutral,show 44*r=11*(4*r) by omega,Mill.Socket.returns]

set_option maxHeartbeats 2000000 in
private theorem bits : ∀ a b : Bool,∀ i : Fin 240,
    (packed a b).testBit i.val=board a b (-96+↑i.val) := by decide +kernel

theorem packet (a b : Bool) : Has (board a b) (-96) 240 (packed a b) :=
  fun i l => bits a b ⟨i,l⟩

theorem sample (a b : Bool) (u : t≤94) (l : 2≤j) (v : j≤48) :
    run (board a b) t j=raw a b t j := by
  have q := ((packet a b).after t (m:=240-2*t) (by omega)) ((j+96).toNat-t) (by omega)
  rw [show -96+↑t+↑((j+96).toNat-t:Nat)=j by omega] at q
  exact q.symm

theorem exchanged (a b : Bool) :
    Copy.flip (run (board a b) 5) 25=run (board (!a) b) 5 := by
  have table : ∀ a b : Bool,∀ i : Fin 11,
      raw (!a) b 5 (15+↑i.val)=if i.val=10 then !raw a b 5 (15+↑i.val)
      else raw a b 5 (15+↑i.val) := by decide +kernel
  funext j
  rw [Copy.flip]
  by_cases u : j<15 ∨ 25<j
  · rw [if_neg (by omega)]
    exact (Mill.Gate.cone (literal a b).1 (by omega)).symm
  let i : Fin 11 := ⟨(j-15).toNat,by omega⟩
  have w : 15+(i.val:Int)=j := by unfold i;dsimp;omega
  have p : j=25 ↔ i.val=10 := by omega
  have g := table a b i
  rw [w] at g
  simp only [p,sample _ _ (show 5≤94 by decide) (show 2≤j by omega) (show j≤48 by omega)]
  exact g.symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duplex
