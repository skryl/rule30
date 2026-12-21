import Rule30.BobbinLogicTailPrimeEpochSplice

/-!
One release selects a digit of the quotient actually present and
writes its complement as the new tag. Two ticks later the selected
digit is a single raw cell. A local gate and the second release take
the new tag as an operand. The latter compares either one or two
digits of the original quotient with the original tag.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Turn.Splice
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000

variable {x s : Tape} {n i : Nat} {b c d : Bool} {u v : Fin 8}

def selected (b : Bool) (u : Fin 8) := u.val.testBit b.toNat
def join3 (x y z : Bool) := phase (x.toNat+2*y.toNat+4*z.toNat)

def operand (b c : Bool) (u : Fin 8) :=
  let x := u.val.testBit 0
  let y := u.val.testBit 1
  let z := u.val.testBit 2
  if b then join3 (x ^^ y ^^ !c) c (y ^^ z ^^ !c)
  else join3 (!c) (!y) (z ^^ (if y then !x else c))

def update (b d : Bool) (v : Fin 8) :=
  if b then
    if v.val.testBit 0=d then phase (v.val ^^^ 2) else v
  else
    if v.val%4=3*d.toNat then phase (v.val ^^^ 4) else v

def enabled (d : Bool) (v : Fin 8) := !(d && v.val.testBit 2)
def test (b c : Bool) (u : Fin 8) :=
  (u.val.testBit 0 == c) && (b || (u.val.testBit 1 == c))

theorem compare (b c : Bool) (u : Fin 8) :
    update b (!selected b u) (operand b c u)≠operand b c u ↔ test b c u=true := by
  decide +revert +kernel

private theorem table : ∀ (b c : Bool) (u : Fin 8),
    let r := sense b (Resume.code c u)
    r 2=(!c) ∧ (r 3 || r 2)=enabled c u ∧
      ∀j : Fin 4, load b (Resume.code c u) j.val=Resume.code (!selected b u) (operand b c u) j.val ∧
        run b (Resume.code c u) j.val=Resume.code c (update b c u) j.val := by
  decide +kernel

theorem decodeCode (h : Same 4 s (Resume.code c u)) : decode s=value u c := by
  have e : ∀ (c : Bool) (u : Fin 8), decode (Resume.code c u)=value u c := by decide +kernel
  exact (decode_same h).trans (e _ _)

theorem transfer (b : Bool) (h : Same 4 s (Resume.code c u)) :
    Same 4 (load b s) (Resume.code (!selected b u) (operand b c u)) := by
  intro j l
  exact (fillLocalMany h (first b).reverse j l).trans ((table b c u).2.2 ⟨j,l⟩).1

theorem applyTag (b : Bool) (h : Same 4 s (Resume.code d v)) :
    Same 4 (run b s) (Resume.code d (update b d v)) := by
  intro j l
  exact (fillLocalMany h (second b).reverse j l).trans ((table b d v).2.2 ⟨j,l⟩).2

theorem localGate (b : Bool) (h : Same 4 s (Resume.code d v)) :
    sense b s 2=(!d) ∧ (sense b s 3 || sense b s 2)=enabled d v := by
  have f : Same 4 (sense b s) (sense b (Resume.code d v)) := fillLocalMany h _
  rw [f 2 (by decide),f 3 (by decide)]
  exact ⟨(table b d v).1,(table b d v).2.1⟩

/-- A second instruction independent of how its operand was produced. -/
theorem command (q : Future x n (post b)) (h : Same 4 (drop x n) (Resume.code d v)) :
    drop (steps x 2) n 2=(!d) ∧
    drop (steps x 3) n 4=(drop (steps x 2) n 4 ^^ enabled d v) ∧
    Same 4 (drop (steps x 24) n) (Resume.code d (update b d v)) ∧
    drop (steps x 26) n 2=(!d) := by
  obtain ⟨p,f,g⟩ := execute q
  have a := localGate b h
  rw [←p] at a
  have e := applyTag b h
  rw [←f] at e
  refine ⟨a.1,?_,e,by rw [g];exact (localGate b e).1⟩
  change push (steps x 2) ((n+2)+2)=_
  rw [push,←a.2]
  rfl

def Output (b c : Bool) (u : Fin 8) (live : Nat → Tape) :=
  let d := !selected b u
  let v := operand b c u
  decode (live 24)=value v d ∧
  live 26 2=selected b u ∧
  live 27 4=(live 26 4 ^^ enabled d v) ∧
  decode (live 48)=value (update b d v) d ∧
  live 50 2=selected b u

theorem dispatch (q : Future x n (finish b)) (h : Same 4 (drop x n) (Resume.code c u)) :
    Output b c u (fun t => drop (steps x t) n) := by
  obtain ⟨a,l⟩ := pass q
  have e := transfer b h
  rw [←a] at e
  obtain ⟨p,v,f,g⟩ := command l e
  rw [Bool.not_not,←steps_add] at p g
  rw [←steps_add,←steps_add] at v
  rw [←steps_add] at f
  exact ⟨decodeCode e,p,v,decodeCode f,g⟩

theorem effect (b d : Bool) (v : Fin 8) :
    (enabled (!d) v≠enabled d v ↔ v.val.testBit 2=true) ∧
    (update b (!d) v≠update b d v ↔ b=true ∨ v.val%4=0 ∨ v.val%4=3) := by
  decide +revert +kernel

end Field.Pair.Prime.Epoch.Half.Memory.Turn.Splice
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
