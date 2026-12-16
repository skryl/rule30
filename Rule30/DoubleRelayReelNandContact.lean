import Rule30.DoubleRelayReelNandLaunch

/-!
The C contact of the selected Four output is the conjunction of A
and B. A one-cell edit there reverses the newly stored NAND precisely
when A is true. The western program and the independent copy of A
are both preserved, so the edited result can be used thereafter.
-/
namespace Rule30.DoubleRelay.Reel.Nand
open Packet Routing Routing.Op
open Plan.Packed (join)
set_option Elab.async false

def touched (x : Row) := Recurrent.toggle (run x 12) 1
def changed (x : Row) : Row := fun i => run (touched x) 14 (i-12)
def altered (p : Pair) : Pair := ((update p).1 ^^ p.1,p.1)

variable {x : Row} {p : Pair}

theorem contactOnly (x : Row) (i : Int) : touched x i≠run x 12 i ↔ i=1 :=
  Recurrent.toggle_one _ _ _

private theorem normal (x : Row) (t : Nat) (i : Int) :
    run (first x) t i=run x (11+t) (i-1) := by
  unfold first
  rw [Recurrent.translate,run_add]

theorem Live.conjunction (h : Live x p) : run x 12 1=(x 3 && x 7) := by
  have e := merged (y:=(second nand.bits nand.cut).load stock.tape) h.instruction h.data
  have a : run (first x) 1 2=(evolve (middle p) 1).testBit 1 :=
    ((e.after (m:=2) 1 (by decide)) 1 (by decide)).symm
  rw [normal] at a
  have u (p : Pair) : (evolve (middle p) 1).testBit 1=(p.1 && p.2) := by
    obtain ⟨a,b⟩ := p
    decide +revert +kernel
  exact a.trans ((u p).trans (congrArg (fun r : Pair => r.1 && r.2) h.data.read.symm))

private def full (p : Pair) (a r : Nat) :=
  join 1 1 a (join 1 30 (join 1 26 771637 (middle p)) r)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
private theorem test (p : Pair) (a : Fin 2) (r : Fin 256) :
    let z := full p a.val r.val
    agree 9 (evolve (evolve z 1 ^^^ (1 <<< 28)) 14)
      (join 1 1 (evolve z 15) (row (altered p)))=true := by
  obtain ⟨b,c⟩ := p
  decide +revert +kernel

private theorem shifted (x : Row) (i : Int) :
    run (Recurrent.toggle (run (first x) 1) 2) 14 i = run (touched x) 14 (i-1) := by
  have e : Recurrent.toggle (run (first x) 1) 2 = fun j => touched x (j-1) := by
    funext j
    rw [Recurrent.toggle,normal,touched,Recurrent.toggle]
    simp only [show (11:Nat)+1=12 by decide,show j-1=1 ↔ j=2 by omega]
  rw [e,Recurrent.translate]

private theorem finish (h : Live x p) :
    changed x (-1)=frame x 1 (-1) ∧ packet (changed x) (altered p) := by
  have l : LeftEq (first x) ((second nand.bits nand.cut).load stock.tape) :=
    sent h.instruction h.data
  have g : Has (first x) (-26) 26 771637 := (readied nand.safe l).1
  have d := merged (y:=(second nand.bits nand.cut).load stock.tape) h.instruction h.data
  obtain ⟨r,v⟩ := more (g.append d) 8
  let a : Fin 2 := ⟨(first x (-27)).toNat,by cases first x (-27) <;> decide⟩
  have u : Has (first x) (-27) 1 a.val := by
    intro i hi
    have z : i=0 := by omega
    subst i
    dsimp [a]
    cases first x (-27) <;> rfl
  have z : Has (first x) (-27) 39 (full p a.val r.val) := u.append v
  have b := Recurrent.changed (z.after (m:=37) 1 (by decide)) 28
  rw [show (-27:Int)+↑(1:Nat)+↑(28:Nat)=2 by decide] at b
  have t := (b.after (m:=9) 14 (by decide)).replace (Nat.le_refl _) (test p a r)
  rw [show (-27:Int)+↑(1:Nat)+↑(14:Nat)= -12 by decide] at t
  have f := Has.split (n:=1) (m:=8) t
  have u : (evolve (full p a.val r.val) 15).testBit 0=frame x 1 (-1) := by
    have c := z.after (m:=1) 15 (by decide) 0 (by decide)
    rw [normal] at c
    exact c
  constructor
  · have a := (f.1 0 (by decide)).symm.trans u
    rw [show (-12:Int)+↑(0:Nat)= -12 by decide,shifted] at a
    rw [changed,show (-1:Int)-12= -12-1 by decide]
    exact a
  · intro i hi
    have a := f.2 i hi
    rw [shifted] at a
    rw [a,changed]
    congr 1
    omega

theorem Live.touched (h : Live x p) : Live (changed x) (altered p) := by
  obtain ⟨l,r⟩ := finish h
  refine ⟨fun i hi => ?_,r⟩
  apply Eq.trans _ (h.next.west i hi)
  by_cases e : i= -1
  · rwa [e]
  · have u : ∀ j, j<1 → Nand.touched x j=run x 12 j := fun j lt => if_neg (by omega)
    rw [changed,Four.leftSame u 14 (i-12) (by omega),← run_add]
    change run x 26 (i-12)=run x 26 (i-12*(1:Int))
    simp

theorem Live.causal (h : Live x p) (k : Nat) :
    let z := frame x k
    run z 12 1=(z 3 && z 7) ∧
    (changed z 3≠frame z 1 3 ↔ z 3=true) ∧
    changed z 7=frame z 1 7 ∧
    ∀ j, read (frame (changed z) j)=states (altered (read z)) j := by
  have g := h.again k
  have e (p : Pair) : (altered p).1≠(update p).1 ↔ p.1=true := by
    obtain ⟨a,b⟩ := p
    decide +revert +kernel
  refine ⟨g.conjunction,?_,?_,?_⟩
  · have v := e (states p k)
    rw [← g.touched.data.read,← g.next.data.read,← g.data.read] at v
    dsimp only [read] at v
    exact v
  · exact (congrArg Prod.snd g.touched.data.read).trans (congrArg Prod.snd g.next.data.read).symm
  · intro j
    rw [g.data.read]
    exact (g.touched.again j).data.read

end Rule30.DoubleRelay.Reel.Nand
