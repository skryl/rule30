import Rule30.TrackSpoolDuoPathMarkWhole
import Rule30.TrackSpoolDuoPathPrefix

/-! Every left-bank token at a fixed pitch. These gates physically
produce the complete retained-marker stream. There is no mask
lookup, branch selection or count in the definition of sample. -/
namespace Rule30.TrackSpool.Duo.Twins.Path.Mark
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
set_option Elab.async false
set_option maxHeartbeats 300000

variable {n : Nat} (p : Program (Fin n)) (q : Fin n) (g : Bool)

def sample (x : Row) (z : Int) (m j : Nat) :=
  let t := date p q m 1+1
  run x t (atStrip p q g z m-↑(index (Twin.symbols n) (radius p q) j)+↑t)

def stream (x : Row) (z : Int) (m k : Nat) :=
  (List.range k).map (sample p q g x z m)

def symbolAt (u : Twin.Bank) (a : Twin.Token) : Sym (Cell n) :=
  .cell (decide (u=[])) (.token q a)

def remaining (v : Twin.Bank) : Tape n := v.map (fun a => .cell false (.token q a))

theorem split (u v : Twin.Bank) (a : Twin.Token) :
    Hit.left q (u++a::v)=Hit.left q u ++ symbolAt q u a :: remaining q v := by
  cases u <;> simp [Hit.left,Track.mark,remaining,symbolAt,List.map_map,Function.comp_def]

theorem splitAll (u v w : Twin.Bank) (a : Twin.Token) :
    symbols q (u++a::v) w=
      (Hit.left q u ++ [symbolAt q u a]) ++ (remaining q v ++ Hit.tail q w) := by
  rw [Hit.split,split];simp only [List.append_assoc,List.cons_append,List.nil_append]

theorem counts (e : p q≠.halt) (u : Twin.Bank) (a : Twin.Token) :
    kept (gateAt p q g) zero (Hit.left q u) (symbolAt q u a)=
      (Twin.hit (Twin.axis (p q)) a && !Twin.finishBit (Twin.axis (p q)) false u) := by
  have d : (scan (gateAt p q g) zero (Hit.left q u)).lo=
      Twin.finishBit (Twin.axis (p q)) false u := by
    have h (b : Bool) (w : Twin.Bank) (k : Quad.Q) :
        (scan (gateAt p q g) k (Track.mark b (w.map (Twin.Cell.token q)))).lo=
          Twin.finishBit (Twin.axis (p q)) k.lo w := by
      induction w generalizing b k with
      | nil => rfl
      | cons t w ih =>
        rw [List.map_cons,LampStop.Bank.markHead,scan,ih,advanceAt,atom,Twin.finishBit]
        simp only [carry,tokenEvent p e]
    exact h true u zero
  rw [kept,bit,d]
  simp only [gateAt,symbolAt,atom,carry,tokenEvent p e,Bool.false_xor]

theorem position (d : Bool) (u v : Twin.Bank) (a : Twin.Token) (b : Bool) :
    ((Twin.halve d b (u++a::v)).map (Twin.hit d))[u.length]?=
      some (Twin.hit d a && !Twin.finishBit d b u) := by
  induction u generalizing b with
  | nil => simp only [List.nil_append,Twin.halve,List.map_cons,Pair.retained];rfl
  | cons t w ih =>
    rw [List.cons_append,Twin.halve,List.map_cons,List.length_cons,List.getElem?_cons_succ,
      Twin.finishBit,ih]

variable {p q} {x : Row} {z : Int} {u v : Twin.Bank}

theorem taken {w : Twin.Bank} {a : Twin.Token}
    (d : Ready p q x z (symbols q (u++a::w) v)) (e : p q≠.halt) :
    let m := (symbols q (u++a::w) v).length
    sample p q g x z m u.length=
      (Twin.hit (Twin.axis (p q)) a && !Twin.finishBit (Twin.axis (p q)) false u) := by
  rw [←counts p q g e]
  dsimp only [sample]
  have h := d.live 1 g
  rw [show record p q g (symbols q (u++a::w) v)=
      record p q g (Hit.left q u ++ symbolAt q u a :: (remaining q w ++ Hit.tail q v))
      by rw [splitAll,List.append_assoc,List.singleton_append]] at h
  have k := literal _ _ _ _ (Hit.left q u) (symbolAt q u a) (remaining q w ++ Hit.tail q v) h
  rw [Hit.sizeLeft] at k
  exact k

theorem atIndex {j : Nat} (h : j<u.length) :
    ∃l r t,u=l++t::r ∧ j=l.length := by
  induction u generalizing j with
  | nil => contradiction
  | cons t v ih =>
    cases j with
    | zero => exact ⟨[],v,t,rfl,rfl⟩
    | succ j =>
      obtain ⟨l,r,b,e,f⟩ := ih (j:=j) (by rw [List.length_cons] at h;omega)
      exact ⟨t::l,r,b,by rw [e];rfl,by rw [f];rfl⟩

theorem bitmap (d : Ready p q x z (symbols q u v)) (e : p q≠.halt) :
    let a := Twin.axis (p q)
    stream p q g x z (symbols q u v).length u.length=
      (Twin.halve a false u).map (Twin.hit a) := by
  have len (a b : Bool) (u : Twin.Bank) : (Twin.halve a b u).length=u.length := by
    induction u generalizing b with
    | nil => rfl
    | cons t v ih => rw [Twin.halve,List.length_cons,ih,List.length_cons]
  apply List.ext_getElem?
  intro j
  by_cases h : j<u.length
  · obtain ⟨b,t,a,rfl,rfl⟩ := atIndex h
    rw [position]
    simp only [stream,List.getElem?_map,List.getElem?_range,h,↓reduceIte]
    exact congrArg some (taken g d e)
  rw [List.getElem?_eq_none (by simp [stream];omega),
    List.getElem?_eq_none (by simp [len];omega)]

end Rule30.TrackSpool.Duo.Twins.Path.Mark
