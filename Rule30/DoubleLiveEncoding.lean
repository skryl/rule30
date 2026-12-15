import Rule30.DoubleLivePack

/-!
Any two finite bead trains and any right word are encoded between
the same alternating and blank tails. For the concrete unary input,
x and y are written independently. Each gets one extra initial bead,
so zero also produces a last-bead comparison.
-/
namespace Rule30.Double.Live
open Rotor.Front.Pair.Compass.Four.Signed (bits value)

structure Job where
  b : Train
  c : Train
  bound : Nat
  word : Nat
  stopB : Ends b bound
  stopC : Ends c bound

def Job.radius (s : Job) := 1+256*s.bound

def Job.patch (s : Job) :=
  pack (level s.b s.c) s.radius ++ List.ofFn fun i : Fin (s.word.log2+1) => s.word.testBit i.val

theorem Job.size (s : Job) :
    s.patch.length=s.radius+1+(s.word.log2+1) := by
  rw [patch,pack_eq,List.length_append,List.length_ofFn,List.length_ofFn]

private def left : Period := ⟨[true,false],by decide⟩
private def right : Period := ⟨[false],by decide⟩

private theorem left_bit (n : Nat) : left.read n=decide (n%2=0) := by
  have t : ∀ i : Fin 2, left.bits.get i=decide (i.val=0) := by decide
  exact t ⟨n%2,by omega⟩

def encoding (load : List Bool → Job) : Encoding where
  left := left
  right := right
  start w := -↑(load w).radius
  data w := (load w).patch

theorem encoded (load : List Bool → Job) (w : List Bool) :
    (encoding load).row w=seed (load w).b (load w).c (load w).word := by
  let s := load w
  funext i
  rw [Encoding.row]
  change (if i< -↑s.radius then left.read (-↑s.radius-i-1).toNat else
    let j := (i- -↑s.radius).toNat
    if h : j<s.patch.length then s.patch.get ⟨j,h⟩
    else right.read (j-s.patch.length))=seed s.b s.c s.word i
  split
  · have e := (fits_seed s.b s.c s.word).left s.stopB s.stopC (-i).toNat
      (by unfold Job.radius at *;omega)
    rw [show -↑(-i).toNat=i by omega] at e
    rw [left_bit,e]
    unfold Job.radius at *
    rw [show (-↑(1+256*s.bound:Nat)-i-1).toNat%2=(-i).toNat%2 by omega]
  dsimp only
  split
  · rename_i h
    rw [List.get_eq_getElem]
    by_cases l : i≤0
    · simp only [Job.patch,pack_eq] at *
      rw [List.getElem_append_left (by rw [List.length_ofFn];omega),List.getElem_ofFn,
        seed,if_pos l,show s.radius-(i- -↑s.radius).toNat=(-i).toNat by omega]
    simp only [Job.patch,pack_eq] at *
    rw [List.getElem_append_right (by rw [List.length_ofFn];omega),List.getElem_ofFn]
    simp only [List.length_ofFn]
    rw [seed,if_neg l,show (i- -↑s.radius).toNat-(s.radius+1)=(i-1).toNat by omega]
  rename_i h
  rw [Job.size] at h
  rw [seed_blank _ _ _ _ (by omega)]
  simp [right,Period.read]

/-- Inclusive unary representation, even when x is zero. -/
def unary (x : Nat) : Train := fun n => decide (n≤x)

def job (x y w : Nat) : Job :=
  ⟨unary x,unary y,max x y+1,w,
    fun n h => decide_eq_false (by omega),fun n h => decide_eq_false (by omega)⟩

private def push : Nat → List Bool → List Bool
  | 0, u => false::u
  | n+1, u => true::push n u

private def pop : List Bool → Nat × List Bool
  | true::u => let p := pop u; (p.1+1,p.2)
  | false::u => (0,u)
  | [] => (0,[])

private theorem pop_push (n : Nat) (u : List Bool) : pop (push n u)=(n,u) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [push,pop,ih]

def input (x y w : Nat) := push x (push y (bits w))

def parse (v : List Bool) :=
  let b := pop v
  let c := pop b.2
  job b.1 c.1 (value c.2).toNat

theorem parse_input (x y w : Nat) : parse (input x y w)=job x y w := by
  simp [parse,input,pop_push,value.bits]

def encoder := encoding parse

theorem prepare (x y w : Nat) :
    encoder.row (input x y w)=seed (unary x) (unary y) w := by
  rw [encoder,encoded,parse_input];rfl

theorem coincidence (x y w t : Nat) :
    (detector false).fires (run (encoder.row (input x y w)) t) ↔ t=64*x+59 ∧ x=y := by
  rw [prepare,(fits_seed _ _ _).event]
  simp only [unary,decide_eq_true_eq,decide_eq_false_iff_not]
  constructor
  · rintro ⟨n,_,_,_,_,_⟩;omega
  rintro ⟨_,_⟩
  exact ⟨x,by omega,by omega,by omega,by omega,by omega⟩

theorem before (x y w t : Nat) :
    (detector true).fires (run (encoder.row (input x y w)) t) ↔ t=64*x+59 ∧ x<y := by
  rw [prepare,(fits_seed _ _ _).event]
  simp only [unary,decide_eq_true_eq,decide_eq_false_iff_not]
  constructor
  · rintro ⟨n,_,_,_,_,_⟩;omega
  rintro ⟨_,_⟩
  exact ⟨x,by omega,by omega,by omega,by omega,by omega⟩

end Rule30.Double.Live
