import Rule30.CompassQueueFlareDriftScanRead

/-! One fixed encoding with two periods of 143. Data locations depend on width alone. Every even-indexed source bit, including any unpromised combination, is placed separately. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Scan

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Duet (Word Cfg)

def width (w : Word) := w.length/2-1
def tap (w : Word) (i : Nat) := w[2*i]?.getD false
def slot (m i : Nat) : Int := 26+286*↑(span m i)
def start (w : Word) := slot (width w) 0
def texture (w : Word) (j : Nat) :=
  if j%572=0 then !(tap w (j/572)) else bit (64+↑j)

def code : Encoding where
  left.bits := List.ofFn fun i : Fin 143 => bit (63-↑i.val)
  left.positive := by rw [List.length_ofFn];decide
  right.bits := List.ofFn fun i : Fin 143 => bit (64+↑i.val)
  right.positive := by rw [List.length_ofFn];decide
  start := start
  data w := List.ofFn fun j : Fin (572*(width w+1)) => texture w j.val

theorem pairs_length (n : Nat) : (pairs n).length=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pairs,List.length_cons,ih];omega

theorem width0 (m : Nat) : width (pairs (m+1))=m := by
  rw [width,pairs_length];omega

theorem width1 {m i : Nat} (l : i≤m) : width (data m i)=m := by
  simp only [width,data,List.length_append,pairs_length,List.length_cons,List.length_nil]
  omega

theorem plain (m r : Nat) : tap (pairs m) r=false := by
  induction m generalizing r with
  | zero => simp [tap,pairs]
  | succ m ih =>
    cases r with
    | zero => rfl
    | succ r =>
      rw [tap,show 2*(r+1)=2*r+1+1 by omega,pairs]
      exact ih r

theorem marked (m i r : Nat) : tap (data m i) r=decide (i=r) := by
  induction i generalizing m r with
  | zero =>
    cases r with
    | zero => rfl
    | succ r =>
      rw [tap,show 2*(r+1)=2*r+1+1 by omega,decide_eq_false (by omega : 0≠r+1)]
      exact plain m r
  | succ i ih =>
    cases r with
    | zero => rfl
    | succ r =>
      rw [tap,show 2*(r+1)=2*r+1+1 by omega,data,pairs,
        show m-(i+1)=m-1-i by omega,show decide (i+1=r+1)=decide (i=r) by simp]
      exact ih (m-1) r

theorem installed (w : Word) (x : Int) :
    code.row w x=if start w≤x ∧ x<start w+572*(↑(width w)+1)
      then texture w (x-start w).toNat else bare x := by
  rw [Encoding.row]
  dsimp only [code]
  split
  · simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [if_neg (by omega),bare];exact same (by unfold start slot at *;omega)
  split
  · rename_i e
    rw [List.length_ofFn] at e
    simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [if_pos (by omega)]
  rename_i e
  rw [List.length_ofFn] at e
  simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  rw [if_neg (by omega),bare];exact same (by unfold start slot at *;omega)

theorem literal {w : Word} {m : Nat} (h : width w=m) {i : Nat} (l : i≤m) :
    code.row w (slot m i)=!(tap w i) := by
  rw [installed,start,h,if_pos (by unfold slot span;omega),
    show (slot m i-slot m 0).toNat=572*i by unfold slot span;omega,texture,
    if_pos (by omega),show 572*i/572=i by omega]

theorem full (m : Nat) : code.row (pairs (m+1))=bare := by
  funext x
  rw [installed]
  split
  · rw [texture]
    split
    · rw [plain,bare,same (j:=64) (by unfold start slot at *;omega)];decide
    rw [bare];exact same (by unfold start slot at *;omega)
  rfl

theorem single {m i : Nat} (l : i≤m) : code.row (data m i)=Copy.flip bare (slot m i) := by
  funext x
  by_cases h : x=slot m i
  · subst x
    rw [literal (width1 l) l,marked,decide_eq_true rfl,Copy.flip,if_pos rfl,bare,same (j:=64) (by unfold slot;omega)]
    decide
  rw [Copy.flip,if_neg h,installed,start,width1 l]
  split
  · rw [texture]
    split
    · rw [marked,decide_eq_false (by unfold slot span at *;omega),bare,
        same (j:=64) (by unfold slot span at *;omega)];decide
    rw [bare];exact same (by unfold slot at *;omega)
  rfl

theorem loaded {m i : Nat} (l : i≤m) : code.row (data m i)=yes (span m i) := by
  rw [single l,yes]
  have v := (Mill.Socket.independent bare (span m i) false false false).1
  rw [(Mill.Socket.ready _).opened.unchanged] at v
  rw [show slot m i=Mill.Socket.lhs (span m i) false by unfold slot Mill.Socket.lhs Mill.Socket.off Mill.base;simp;omega]
  exact v.symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Scan
