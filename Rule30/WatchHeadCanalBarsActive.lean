import Rule30.WatchHeadCanalBarsTwins

/-! The timing bits are live data. Their two literal occurrences
write U in the raw input and those two U are actually read with
empty appendants in the following generation. -/
namespace Rule30.SparseTag.Square.Bars
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state elapsed)
open Pivot (domain)
open Tide (writes)
set_option maxRecDepth 4500

theorem packedAppend (xs ys : Bits) : packed (xs++ys)=packed xs++packed ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,packed,packed,ih,List.append_assoc]

theorem tokensAppend (xs ys : Bits) : tokens (xs++ys)=tokens xs++tokens ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,tokens,tokens,ih,List.append_assoc]

private theorem slotSeven (p : Bool) (u : Bits) :
    let y := At (atPhase 0 (option p++u)) 7
    y.phase.val=7 ∧ y.tape.head?=some p := by
  have g : Sweep 0 (List.replicate 7 false) 7 [] False :=
    (pass 0 (List.replicate 7 false)).iff (by decide +kernel)
  have t : option p=List.replicate 7 false++(p::List.replicate 6 false) := by cases p <;> rfl
  have f := g.arrival ((p::List.replicate 6 false)++u)
  rw [List.length_replicate] at f
  dsimp only
  rw [t,List.append_assoc,f]
  exact ⟨rfl,rfl⟩

private theorem slotAt (p : Bool) (u : Bits) (d : Nat) (l : d=7 ∨ d=35) :
    let y := At (atPhase 0 (bar p++u)) d
    y.phase.val=7 ∧ y.tape.head?=some p := by
  dsimp only
  rw [bar,List.append_assoc]
  rcases l with rfl|rfl
  · exact slotSeven p _
  have s := pass 0 (option p++frame Strike.D)
  have t := s.next ((option p++frame Strike.D)++u) 7
  rw [List.append_assoc,List.append_assoc,
    show (option p++frame Strike.D).length=28 by cases p <;> rfl] at t
  have f : (scan 0 (option p++frame Strike.D)).phase=0 := by cases p <;> decide +kernel
  rw [f] at t
  rw [List.append_assoc,List.append_assoc,t,List.append_assoc]
  exact slotSeven p _

private theorem erasedSlot (u : Bits) (d : Nat) (l : d=0 ∨ d=14) :
    let y := At (atPhase 0 (stream (lettersAt true)++u)) d
    y.phase.val=0 ∧ y.tape.head?=some true ∧ program.rules y.phase=[] := by
  rcases l with rfl|rfl
  · exact ⟨rfl,rfl,rfl⟩
  have f : Pass 0 [Strike.U,Strike.D] 0 [Strike.D] False :=
    (check 0 [Strike.U,Strike.D]).iff (by decide +kernel)
  have t := f.arrival (stream [Strike.U,Strike.D]++u)
  rw [show (stream [Strike.U,Strike.D]).length=14 from rfl] at t
  dsimp only
  rw [show lettersAt true=[Strike.U,Strike.D]++[Strike.U,Strike.D] from rfl,
    stream_append,List.append_assoc,t]
  exact ⟨rfl,rfl,rfl⟩

theorem writesAt (ys zs w : Bits) (p : Bool) (d : Nat) (l : d=7 ∨ d=35) :
    let i := 56*ys.length+d
    let y := state program (input (ys++p::zs) w) i
    y.phase.val=7 ∧ y.tape.head?=some p ∧ (writes y ↔ p=true) := by
  have a : ∀y : State,y.phase.val=7 → y.tape.head?=some p →
      y.phase.val=7 ∧ y.tape.head?=some p ∧ (writes y ↔ p=true) := by
    intro y e f
    have q : y.phase=⟨7,by decide⟩ := Fin.ext e
    refine ⟨e,f,?_⟩
    rw [writes,f,q]
    exact ⟨fun g => Option.some.inj g.1,fun g => ⟨congrArg some g,by decide⟩⟩
  dsimp only
  rw [input,packedAppend,packed,List.append_assoc,←sizeWord]
  change let y := At (atPhase 0 (packed ys++((bar p++packed zs)++w))) ((packed ys).length+d)
         y.phase.val=7 ∧ y.tape.head?=some p ∧ (writes y ↔ p=true)
  rw [(warm ys).next,List.append_assoc,List.append_assoc]
  exact a _ (slotAt p _ d l).1 (slotAt p _ d l).2

theorem active (n : Nat) (ys zs w : Bits) (u : domain n w) (p : Bool)
    (d : Nat) (l : d=7 ∨ d=35) :
    let xs := ys++p::zs
    let v := input xs w
    let i := 56*ys.length+d
    let y := state program v i
    let q := clock n xs w
    let t := elapsed program v i
    i<extent n xs.length ∧ (writes y ↔ p=true) ∧
    q.State y t ∧ q.parse (q.row t) (3*i) y.tape=true := by
  have e : 56*ys.length+d<extent n (ys++p::zs).length := by
    rw [extent,List.length_append,List.length_cons];omega
  have g := late n (ys++p::zs).length (highs (ys++p::zs))
  have c := advancing n (ys++p::zs) w u (56*ys.length+d) (by intro;unfold indexAt;omega)
  exact ⟨e,(writesAt ys zs w p d l).2.2,c.1,c.2.1⟩

theorem consumed (n : Nat) (ys zs : Bits) (d : Nat) (l : d=0 ∨ d=14) :
    let xs := ys++true::zs
    let v := input xs (intact n)
    let i := extent n xs.length+((stream (tokens ys)).length+d)
    let y := state program v i
    y.phase.val=0 ∧ y.tape.head?=some true ∧ program.rules y.phase=[] := by
  dsimp only
  rw [state,Focus.Path.plus]
  change let y := At (At (CTS.initial program (input (ys++true::zs) (intact n)))
                (extent n (ys++true::zs).length)) ((stream (tokens ys)).length+d)
         y.phase.val=0 ∧ y.tape.head?=some true ∧ program.rules y.phase=[]
  rw [(initial n _).1,stage,tokensAppend,tokens,List.append_assoc,stream_append,(cool ys).next,
    List.append_assoc,stream_append,List.append_assoc]
  exact erasedSlot _ d l

end Rule30.SparseTag.Square.Bars
