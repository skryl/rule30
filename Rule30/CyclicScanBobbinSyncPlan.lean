import Rule30.CyclicScanBobbinSyncFragments

/-! The nonlinear and unary corrections combine to a single four-sweep gate with fixed raw command cost on all assignments. The next gate still sees an ordinary empty or singleton carrier. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Sync
open HiddenTile.Ivy.Fifo (Word line)
open Slot Gate
set_option Elab.async false

variable {a b : Bool} {p q : List Slot} {t d : Nat} {v : Tape}

theorem raw.append (a b : Bool) (p q : List Slot) : raw (p++q) a b=raw p a b++raw q a b :=
  List.flatMap_append

theorem Bill.more (h : Bill p a b v t) (g : Bill q a b [] d) :
    Bill (p++q) a b v (t+d) := by
  rw [Bill,raw.append,h.1.costAppend g.1,h.2,g.2]
  exact ⟨by simpa only [List.append_nil] using h.1.append g.1,rfl⟩

def exchange (p : List Slot) := p.map fun s => match s with
  | first => second
  | second => first
  | s => s

theorem swapped (p : List Slot) (a b : Bool) : raw (exchange p) a b=raw p b a := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    rw [exchange,List.map_cons,←exchange,raw,List.flatMap_cons,raw,List.flatMap_cons,
      ←raw,←raw,ih]
    cases s <;> rfl

theorem Bill.flip (h : Bill p a b v t) : Bill (exchange p) b a v t := by
  rw [Bill,swapped]
  exact h

theorem bundle (a b : Bool) : Bill (five channel) a b [] (four a b 725 775 705 725) := by
  let u := pulse (a && !b)
  let z := raw channel a b
  have h : Runs 3 z u := (channeled a b).1
  have e : Runs 3 (raw (five channel) a b) (u++u++u++u++u) := by
    rw [five,raw.append,raw.append,raw.append,raw.append]
    exact (((h.append h).append h).append h).append h
  have r (c : Bool) : Runs 1 (pulse c++pulse c++pulse c++pulse c++pulse c) [] :=
    Runs.step (by cases c <;> decide +kernel)
  refine ⟨e.chain (r _),?_⟩
  rw [show 4=3+1 from rfl,e.costChain]
  have k : paid 3 (raw (five channel) a b) = 5*(four a b 145 155 140 145) := by
    rw [five,raw.append,raw.append,raw.append,raw.append]
    change paid 3 (z++z++z++z++z)=_
    have f : paid 3 z=four a b 145 155 140 145 := (channeled a b).2
    rw [(((h.append h).append h).append h).costAppend h,
      ((h.append h).append h).costAppend h,(h.append h).costAppend h,h.costAppend h,f]
    omega
  rw [k]
  unfold u
  cases a <;> cases b <;> decide +kernel

def balance := five channel ++ exchange (five channel) ++ equalizer

theorem balanced (a b : Bool) : Bill balance a b [] (four a b 1595 1605 1605 1605) := by
  have c : four a b 725 775 705 725+four b a 725 775 705 725+four a b 145 125 125 155=
      four a b 1595 1605 1605 1605 := by cases a <;> cases b <;> rfl
  rw [←c]
  exact ((bundle a b).more (bundle b a).flip).more (equalized a b)

def trim := five [first]

def tail : Gate → List Slot
  | both => exchange (short ++ trim)
  | neither => short ++ short ++ short ++ trim ++ trim ++ trim ++ exchange (short ++ trim ++ trim)

def tailCost : Gate → Bool → Bool → Nat
  | both,a,b => four a b 90 75 90 75
  | neither,a,b => four a b 360 350 315 305

theorem trimmed (g : Gate) (a b : Bool) : Bill (tail g) a b [] (tailCost g a b) := by
  cases g with
  | both =>
    have c : (if b then 70 else 90)+(if b then 5 else 0)=tailCost both a b :=
      by cases a <;> cases b <;> rfl
    rw [←c]
    exact ((shortened b a).more (lengthened b a)).flip
  | neither =>
    let i := if a then 70 else 90
    let j := if a then 5 else 0
    let k := if b then 70 else 90
    let l := if b then 5 else 0
    have c : i+i+i+j+j+j+(k+l+l)=tailCost neither a b := by
      unfold i j k l
      cases a <;> cases b <;> rfl
    rw [←c]
    have p := shortened a b
    have q := lengthened a b
    have f := (((shortened b a).more (lengthened b a)).more (lengthened b a)).flip
    exact (((((p.more p).more p).more q).more q).more q).more f

def plan (g : Gate) := action g ++ balance ++ tail g

def price : Gate → Nat
  | both => 2015
  | neither => 2275

theorem fires (g : Gate) (a b : Bool) :
    Bill (plan g) a b (pulse (g.result a b)) (price g) := by
  have c : actionCost g a b+four a b 1595 1605 1605 1605+tailCost g a b=price g :=
    by cases g <;> cases a <;> cases b <;> rfl
  rw [←c]
  exact ((acted g a b).more (balanced a b)).more (trimmed g a b)

theorem lengths : (plan both).length=572 ∧ (plan neither).length=667 := by decide +kernel

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Sync
