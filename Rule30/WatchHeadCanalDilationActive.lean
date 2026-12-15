import Rule30.WatchHeadCanalDilationRigidity

/-! Every high mode supplies ten genuine U writes and every
one of these generated U is consumed at phase zero. The lower
mode leaves all five phase-seven selectors dark. -/
namespace Rule30.SparseTag.Square.Dilation
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state elapsed)
open Pivot (domain)
set_option maxRecDepth 4500

theorem leadAppend (xs ys : Bits) : lead (xs++ys)=lead xs++lead ys := by
  induction xs with
  | nil => rfl
  | cons p xs ih => rw [List.cons_append,lead,lead,ih,List.append_assoc]

theorem modesAppend (xs ys : Bits) : modes (xs++ys)=modes xs++modes ys := by
  induction xs with
  | nil => rfl
  | cons p xs ih => rw [List.cons_append,modes,modes,ih,List.append_assoc]

private theorem slot (p : Bool) (w : Bits) (d : Nat) (h : d=7 ∨ (d=35 ∧ p=true)) :
    let y := At (atPhase 0 (tile p++w)) d
    y.phase.val=7 ∧ y.tape.head?=some p ∧ (Tide.writes y ↔ p=true) := by
  cases p
  · have l : d=7 := by simp at h;exact h
    subst d
    have g : Sweep 0 (List.replicate 7 false) 7 [] False :=
      (pass 0 (List.replicate 7 false)).iff (by decide +kernel)
    have f := g.arrival (false::((tile false).drop 8++w))
    rw [List.length_replicate] at f
    dsimp only
    rw [show tile false++w=List.replicate 7 false++(false::((tile false).drop 8++w)) from rfl,f]
    exact ⟨rfl,rfl,fun a => False.elim (Bool.false_ne_true (Option.some.inj a.1)),
      fun a => False.elim (Bool.false_ne_true a)⟩
  have g := Bars.writesAt [] [] w true d (by simp at h;exact h)
  simp only [Bars.input,List.nil_append,Bars.packed,List.append_nil,
    List.length_nil,Nat.mul_zero,Nat.zero_add] at g
  exact ⟨g.1,g.2.1,by simpa using g.2.2⟩

def part (ys : Bits) (p : Bool) (k : Nat) := lead ys++copies (tile p) k

theorem splitRaw (ys zs w : Bits) (p : Bool) (k : Nat) (l : k<5) :
    ∃v,raw (ys++p::zs) w=part ys p k++(tile p++v) := by
  rw [raw,leadAppend,lead,block,show 5=k+(4-k+1) by omega,Square.join,copies,part]
  simp only [List.append_assoc]
  exact ⟨_,rfl⟩

theorem active (n : Nat) (ys zs w : Bits) (u : domain n w) (p : Bool)
    (k : Nat) (l : k<5) (d : Nat) (h : d=7 ∨ (d=35 ∧ p=true)) :
    let xs := ys++p::zs
    let i := (part ys p k).length+d
    let v := raw xs w
    let y := state program v i
    let q := clock n xs w
    let t := elapsed program v i
    i<extent n xs.length ∧ y.phase.val=7 ∧ y.tape.head?=some p ∧
    (Tide.writes y ↔ p=true) ∧ q.State y t ∧ q.parse (q.row t) (3*i) y.tape=true := by
  obtain ⟨v,a⟩ := splitRaw ys zs w p k l
  have e : (part ys p k).length+d<extent n (ys++p::zs).length := by
    rw [←length n _ w u,a,List.length_append,List.length_append]
    cases p <;> simp [show (tile false).length=42 from rfl,show (tile true).length=56 from rfl] <;> omega
  have c := advancing n (ys++p::zs) w u ((part ys p k).length+d) (by
    have := late n (ys++p::zs);omega)
  have t := ((leadWrites ys).join (copiesWrite p k)).next (tile p++v) d
  change At (atPhase 0 (part ys p k++(tile p++v))) ((part ys p k).length+d)=_ at t
  rw [List.append_assoc] at t
  have z : let y := state program (raw (ys++p::zs) w) ((part ys p k).length+d)
           y.phase.val=7 ∧ y.tape.head?=some p ∧ (Tide.writes y ↔ p=true) := by
    rw [a,show state program (part ys p k++(tile p++v)) ((part ys p k).length+d)=_ from t]
    exact slot p _ d h
  exact ⟨e,z.1,z.2.1,z.2.2,c.1,c.2.1⟩

def priorModes (ys : Bits) (k : Nat) := modes ys++List.replicate k true

theorem consume (n : Nat) (ys zs : Bits) (k : Nat) (l : k<5)
    (d : Nat) (h : d=0 ∨ d=14) :
    let xs := ys++true::zs
    let i := extent n xs.length+((stream (Bars.tokens (priorModes ys k))).length+d)
    let v := raw xs (intact n)
    let y := state program v i
    let q := clock n xs (intact n)
    let t := elapsed program v i
    i<command n xs ∧ y.phase.val=0 ∧ y.tape.head?=some true ∧ program.rules y.phase=[] ∧
    q.State y t ∧ q.parse (q.row t) (3*i) y.tape=true := by
  let xs := ys++true::zs
  let i := extent n xs.length+((stream (Bars.tokens (priorModes ys k))).length+d)
  let tail := List.replicate (4-k) true++modes zs
  have split : modes xs=priorModes ys k++true::tail := by
    unfold xs priorModes tail
    rw [modesAppend,modes,List.append_assoc,←List.cons_append,←List.replicate_succ,
      ←List.append_assoc (List.replicate k _),List.replicate_append_replicate,
      show k+(4-k+1)=5 by omega]
  have e : (priorModes ys k).length<(modes xs).length := by
    rw [split,List.length_append,List.length_cons];omega
  have bound : i<command n xs := by
    have := Bars.small (priorModes ys k)
    unfold i extent command Bars.indexAt Bars.command Bars.extent Square.index
    rw [lineSize,Bars.sizeTokens,Nat.mul_add _ (Depth.rounds _),←modeCount]
    dsimp only
    omega
  have a : domain n (intact n) := .inl (.inl rfl)
  have u := advancing n xs _ a i (fun _ => Nat.le_of_lt bound)
  have f : let y := state program (raw xs (intact n)) i
           y.phase.val=0 ∧ y.tape.head?=some true ∧ program.rules y.phase=[] := by
    rw [later n xs _ a i (by unfold i;omega)]
    unfold i extent
    rw [←modeCount,split]
    exact Bars.consumed n _ _ d h
  exact ⟨bound,f.1,f.2.1,f.2.2,u.1,u.2.1⟩

end Rule30.SparseTag.Square.Dilation
