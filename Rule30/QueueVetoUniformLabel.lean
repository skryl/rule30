import Rule30.QueueVetoUniformSimulation

/-! The physical row determines every nonempty label. The last occupied
site identifies the width. The immediately preceding cell identifies
the selector. Ordinary gate writes recover all remaining bits. -/
namespace Rule30.QueueVeto.Frontier.Uniform
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition

def selectorAt (n : Nat) := top n-1+↑(launch n)
def gateAt (n k : Nat) := selectorAt n-7*↑k-7
def inspect (n k : Nat) (late : Bool) := launch n+(9*k+Trace.delay late)
def decode (n : Nat) (x : Row) : Word :=
  List.ofFn fun i : Fin n => run x (inspect n i.val false) (gateAt n i.val)

variable (w : Word) (b : Bool)

theorem last : boot w b (top w.length)=true := by
  rw [boot,Copper.place,top,show shift w.length+(crown w.length-shift w.length)=
      crown w.length by omega,upper _ _ _ (Int.le_refl _),train,
    if_neg (by unfold crown;omega),if_neg (by unfold crown;omega),decide_eq_true rfl]

theorem formula (n : Nat) : top n=crown n+739*↑(power n)+↑(epoch n)+31 := by
  have t : epoch n≤power n := by
    have u := geometry n
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold top shift hubAt Copper.port cut flight links arrival
  rw [twice]
  omega

theorem strict {i j : Nat} (l : i<j) : top i<top j := by
  have g := geometry i
  have h := geometry j
  have d : power i≤power j := Nat.pow_le_pow_right (by decide) (by omega)
  have e : epoch i≤epoch j := Nat.pow_le_pow_right (by decide) (by omega)
  rw [formula,formula]
  unfold crown edge
  omega

theorem selector :
    run (boot w b) (launch w.length) (selectorAt w.length)= !b := by
  have l : cut w.length≤edge w.length := by unfold cut edge;omega
  have h : frame (line w b) (launch w.length) (edge w.length)=train w b (edge w.length) := by
    unfold line Copper.plug
    rw [Ruler.same (Copper.upper _ _ _ _) _ _ l,prepare,Copper.lower _ _ _ _ _
      (by unfold crown;omega)]
  rw [boot,Copper.translate,show shift w.length+selectorAt w.length=
    edge w.length+↑(launch w.length) by unfold selectorAt top crown;omega]
  exact h.trans (by simp [train])

private theorem toggle (t : Nat) :
    frame (line w b) t (edge w.length)=(line w b (edge w.length) ^^ odd t) := by
  induction t with
  | zero => simp [Ruler.origin,odd]
  | succ t ih =>
    have a : frame (line w b) t (edge w.length+1)=true := by
      have l : crown w.length≤edge w.length+1 := Int.le_refl _
      rw [Ruler.same (upper w b) _ _ l,moving w b _ _ l,train,if_neg (by omega),if_neg (by omega)]
      exact decide_eq_true rfl
    have z : odd (t+1)= !odd t := by
      unfold odd
      by_cases f : t%2=1
      · rw [decide_eq_true f,decide_eq_false (by omega)];rfl
      rw [decide_eq_false f,decide_eq_true (by omega)];rfl
    rw [HiddenTile.advance,ih,localRule,a,z]
    cases line w b (edge w.length) <;> cases odd t <;> rfl

theorem literal :
    (boot w b (top w.length-1) ^^ odd (launch w.length))= !b := by
  rw [←selector,boot,Copper.place,Copper.translate,
    show shift w.length+(top w.length-1)=edge w.length by unfold top crown;omega,
    show shift w.length+selectorAt w.length=edge w.length+↑(launch w.length) by
      unfold selectorAt top crown;omega]
  exact (toggle w b _).symm

theorem alignedSite : selectorAt w.length=Trace.inputSite w b := by
  unfold selectorAt top crown Trace.inputSite Trace.offset
  rw [(schedule w b).1,(schedule w b).2.2.2]
  omega

theorem writes (k : Nat) (h : k<w.length) :
    run (boot w b) (inspect w.length k false) (gateAt w.length k)=w[k] := by
  have p : w=w.take k++w[k]::w.drop (k+1) := by
    rw [←List.drop_eq_getElem_cons h,List.take_append_drop]
  have q := (Trace.writes w b _ _ _ p).2.1
  rw [List.length_take_of_le (Nat.le_of_lt h)] at q
  rw [inspect,gateAt,alignedSite w b,(schedule w b).1,Nat.add_assoc,observe]
  exact q

theorem recover : decode w.length (boot w b)=w := by
  apply List.ext_getElem (by simp [decode])
  intro i _ l
  simp only [decode,List.getElem_ofFn]
  exact writes w b i l

end Rule30.QueueVeto.Frontier.Uniform
