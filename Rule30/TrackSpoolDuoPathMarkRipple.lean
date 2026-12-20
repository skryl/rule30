import Rule30.TrackSpoolDuoPathMarkSift

/-! A complete bit-for-bit difference law for the physical output.
Clear any retained first marker. On every later token, the second
survivor indicator flips exactly at candidates of the second axis.
For repeated decrements of one register each observation is one
literal site, regardless of the bank length. -/
namespace Rule30.TrackSpool.Duo.Twins.Path.Mark
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open Quad (Q)
set_option Elab.async false
set_option maxHeartbeats 250000

def difference := List.zipWith (fun (a b : Bool) => a ^^ b)

theorem swap (g : Action) (d : Q) :
    advance g (Pair.changed d)=Pair.changed (advance g d) := by
  simp [advance,Pair.changed]

theorem changes (d k : Bool) (b : Q) (w : Twin.Bank) :
    difference (sift d k b w) (sift d k (Pair.changed b) w)=
      (Twin.halve d b.lo w).map (Twin.hit k) := by
  induction w generalizing b with
  | nil => rfl
  | cons t v ih =>
    rw [siftCons,siftCons,swap,difference,List.zipWith_cons_cons,←difference,ih,
      toggled,Twin.halve,List.map_cons]
    simp [retain,countGate,advance]

variable {n : Nat} (p : Program (Fin n)) (q : Fin n) (g : Bool)
    (l : Twin.Bank) (a : Twin.Token) (r v : Twin.Bank)

theorem shape : remaining q r = Track.mark false (r.map (Twin.Cell.token q)) := by
  cases r <;> simp [remaining,Track.mark,List.map_map,Function.comp_def]

def state := scan (gateAt p q g) zero (Hit.left q l++[symbolAt q l a])

def suffixRead (single : Bool) (z : Int) (m : Nat) (y : Row) :=
  readout (Twin.symbols n) (radius p q) single y (date p q m 2)
    (seam p q g z m (l.length+1)) r.length

variable {p q g l a r v} {z : Int} {x : Row} {single : Bool}

theorem ripple (d : Ready p q x z (symbols q (l++a::r) v)) (e : Twin.mode (p q)=.prefix)
    (f : p (Pair.dest p q g)≠.halt) (k : single=true → nextAxis p q g=axis p q)
    (lit : sample p q g x z (symbols q (l++a::r) v).length l.length=true) :
    let w := symbols q (l++a::r) v
    let m := w.length
    let i := index (Twin.symbols n) (radius p q) l.length
    let y := Hit.trial p q g w x z i
    let b := state p q g l a
    let j := suffixRead p q g l r single z m
    let u := j (run x (date p q m 2))
    let u' := j y
    u=sift (axis p q) (nextAxis p q g) b r ∧
    u'=sift (axis p q) (nextAxis p q g) (Pair.changed b) r ∧
    difference u u'=(Twin.halve (axis p q) b.lo r).map (Twin.hit (nextAxis p q g)) := by
  let u := Hit.left q l++[symbolAt q l a]
  let t := remaining q r++Hit.tail q v
  let A := Twin.symbols n
  let R := radius p q
  let U := gateAt p q g
  have h : p q≠.halt := by intro z;rw [z] at e;contradiction
  rw [taken _ d h,←counts p q g h] at lit
  rw [splitAll] at d
  have post := posterior d (singleton A R U zero _ _ lit)
    (shortIndex A R U (Hit.left q l) (symbolAt q l a) [])
  have pre := d.live 2 g
  have fence : record p q g (u++t)=record p q g u ++ record p q g t := by
    rw [record,strip,List.flatMap_append];rfl
  rw [fence] at pre
  have pre' := Quad.jump (v:=record p q g t) pre (carryOut A R U zero u)
  rw [record,total] at pre'
  have tail : record p q g t=record p q g (Track.mark false (r.map (Twin.Cell.token q))) ++
      record p q g (Hit.tail q v) := by
    unfold t;rw [shape,record,strip,List.flatMap_append];rfl
  have b₀ := original (a:=A) (u:=U) (v:=t) pre'
  change Slice _ _ _ _ (record p q g t) at b₀
  dsimp only at post
  rw [tail] at b₀ post
  have k₀ := measure p q g r false e f k b₀.head
  have k₁ := measure p q g r false e f k post.head
  have len : u.length=l.length+1 := by unfold u;rw [List.length_append,Hit.sizeLeft];rfl
  rw [len] at k₀
  rw [show (Hit.left q l++[symbolAt q l a]).length=l.length+1 from len,Hit.sizeLeft] at k₁
  dsimp only
  rw [splitAll]
  refine ⟨k₀,k₁,?_⟩
  exact (congr (congrArg difference k₀) k₁).trans (changes ..)

end Rule30.TrackSpool.Duo.Twins.Path.Mark
