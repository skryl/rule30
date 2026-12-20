import Rule30.LampStopBankSiftGate
import Rule30.LampStopBankTwinResult

/-!
Read one raw cell at each token. The entire selected-axis projection
of the left bank after a decrement is present, including its blanks.
No input token or accumulated parity enters the decoder.
-/
namespace Rule30.LampStop.Bank.TwinGate
open TrackSpool.Duo (Action)
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
set_option Elab.async false
set_option maxHeartbeats 2200000

def stream (x : Row) (n : Nat) : Nat → Nat → Nat → List Bool
  | _,_,0 => []
  | i,l,k+1 => run x (Sift.tick i) (Sift.site n (l-1)) :: stream x n (i+1) (l-1) k

def tape (x : Row) (n m : Nat) := stream x (2*n) n n m

theorem hit (d b : Bool) (a : Twin.Token) :
    Twin.hit d (Twin.sift d (b ^^ Twin.hit d a) a)=
      (Twin.hit d a && (b ^^ Twin.hit d a)) := by
  cases d <;> cases b <;> cases a with
  | none => rfl
  | some x => cases x <;> rfl

variable {x : Row}

theorem stripe (d : Bool) (u : List Action) (a : Twin.Bank) (v : List Action)
    (f : TrackSpool.Quad.Q → Bool) {b : Bool}
    (z : scan zero u=⟨b,false⟩)
    (h : ∀i<cut (u++tokens d a++v).length,x i=board zero (u++tokens d a++v) f i) :
    stream x (u++tokens d a++v).length u.length (a.length+v.length) a.length=
      (Twin.halve d b a).map (Twin.hit d) := by
  induction a generalizing u b with
  | nil => rfl
  | cons t a ih =>
    let p := Sift.token (Twin.hit d t)
    have eq : u++tokens d (t::a)++v=u++p::(tokens d a++v) := by
      rw [List.append_assoc,tokens,List.map_cons,List.cons_append]
      rfl
    have eq' : u++[p]++tokens d a++v=u++p::(tokens d a++v) := by
      simp only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]
    rw [eq] at h ⊢
    have g := Sift.exposed zero u (tokens d a++v) f z (Twin.hit d t) h
    have a1 : scan zero (u++[p])=⟨b ^^ Twin.hit d t,false⟩ := by
      rw [join,z];rfl
    have rest := ih (u++[p]) a1 (by rw [eq'];exact h)
    rw [eq',show (u++[p]).length=u.length+1 by simp] at rest
    rw [List.length_cons,stream,show a.length+1+v.length-1=a.length+v.length by omega,
      Twin.halve,List.map_cons,hit,rest]
    dsimp only at g
    rw [show (tokens d a++v).length=a.length+v.length by simp [tokens]] at g
    exact congrArg (fun s => s :: (Twin.halve d (b ^^ Twin.hit d t) a).map (Twin.hit d)) g

variable {Q : Type} (p : Program Q) (s : Two.Config Q) {u v : Twin.Bank}
  (l : Twin.Fit s u) (r : Twin.Fit s v) (h : Twin.mode (p s.pc)=.prefix)
  (west : ∀i<seam (Twin.load s.pc u v).length,x i=code (Twin.controller p) (Twin.load s.pc u v) i)
include l r h west

theorem display :
    let d := Twin.axis (p s.pc)
    tape x (Twin.load s.pc u v).length u.length=(Twin.halve d false u).map (Twin.hit d) := by
  let c := Twin.controller p
  let w := Twin.load s.pc u v
  let d := Twin.axis (p s.pc)
  let a := first c w
  let k := right p s.pc v
  have g : a++tokens d u++k=both c w := (split p h).symm
  have e : scan zero a=⟨false,false⟩ := requestStrip p (Twin.same l r _) h
  have z := stripe (x:=x) d a u k (testHead c w) e (by rw [g,short];exact west)
  have m : u.length+k.length=w.length := by
    simp [k,w,Twin.load,right,tokens]
  have len : a.length=w.length := firstSize c w
  rw [g,short,m,len] at z
  exact z

end Rule30.LampStop.Bank.TwinGate
