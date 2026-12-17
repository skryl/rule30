import Rule30.PentaTollSwiftWakeLoad

/-!
The two gate results return to adjacent cells for a zero test. At
tick 248 the two moving registers reproduce the NAND and XOR made
at ticks 1 and 2. The eastern guard equals the complement of the
input phase, so the next Rule 30 update computes NOR. Every 256
ticks all these gates recur farther east. Their low register states
repeat while the higher digits run through every finite assignment.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake
open Ruler Transit.Front
open Rule30.Packet (evolve)
open Rotor.Front.Pair.Compass.Pulse (update)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2200000

variable {x : Row} {q b : Bool} {r : Nat → Int}

theorem Loaded.repeats (e : Loaded x q b) (t k : Nat) (j : Int) (l : 3≤j) :
    Ruler.frame x (t+256*k) j=Ruler.frame x t j := by
  have a : Rightmost (Ruler.frame x 128) x 3 := e.tap ⟨7,by decide⟩
  have g (u : Nat) : Rightmost (Ruler.frame x (u+128)) (Ruler.frame x u) 3 := by
    rw [Nat.add_comm,add]
    exact Ruler.front a u
  induction k with
  | zero => simp
  | succ k ih =>
    let u := t+256*k
    rw [Nat.mul_succ,←Nat.add_assoc,show t+256*k+256=u+128+128 by unfold u;omega]
    refine Eq.trans ?_ ih
    by_cases v : j=3
    · subst j
      exact (show ∀ a b c : Bool, a≠b → b≠c → a=c by decide) _ _ _
        (g (u+128)).1 (g u).1
    exact ((g (u+128)).2 _ (by omega)).trans ((g u).2 _ (by omega))

private theorem computed (q b : Bool) :
    (evolve (word q b) 1).testBit 4=(!(q && b)) ∧
    (evolve (word q b) 2).testBit 3=(q ^^ b) ∧
    (evolve (word q b) 248).testBit 4=(!(q && b)) ∧
    (evolve (word q b) 248).testBit 3=(q ^^ b) ∧
    (evolve (word q b) 248).testBit 5=(!q) := by
  cases q <;> cases b <;> decide +kernel

/-- True on either western installation. The turn table never enters
the eastern computation. -/
theorem Loaded.gates (e : Loaded x q b) (k : Nat) :
    Ruler.frame x (1+256*k) 4=(!(q && b)) ∧
    Ruler.frame x (2+256*k) 3=(q ^^ b) ∧
    Ruler.frame x (248+256*k) 4=Ruler.frame x (1+256*k) 4 ∧
    Ruler.frame x (248+256*k) 3=Ruler.frame x (2+256*k) 3 ∧
    Ruler.frame x (248+256*k) 5=(!q) ∧
    Ruler.frame x (249+256*k) 3=(!(q || b)) := by
  obtain ⟨a,c,d,f,g⟩ := computed q b
  have u : Ruler.frame x 1 4=(!(q && b)) := (e.bit 1 4).trans a
  have v : Ruler.frame x 2 3=(q ^^ b) := (e.bit 2 3).trans c
  have w : Ruler.frame x 248 4=(!(q && b)) := (e.bit 248 4).trans d
  have z : Ruler.frame x 248 3=(q ^^ b) := (e.bit 248 3).trans f
  have y : Ruler.frame x 248 5=(!q) := (e.bit 248 5).trans g
  rw [e.repeats 1 k 4 (by decide),e.repeats 2 k 3 (by decide),
    e.repeats 248 k 4 (by decide),e.repeats 248 k 3 (by decide),
    e.repeats 248 k 5 (by decide),e.repeats 249 k 3 (by decide),u,v,w,z,y]
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  rw [show 249=248+1 by decide,tick,control,show (3:Int)+1=4 by decide,
    show (3:Int)+2=5 by decide,z,w,y]
  cases q <;> cases b <;> rfl

theorem Loaded.physical (e : Loaded x q b) :
    run x 1 5=(!(q && b)) ∧ run x 2 5=(q ^^ b) ∧
    run x 248 252=run x 1 5 ∧ run x 248 251=run x 2 5 ∧
    run x 248 253=(!q) ∧ run x 249 252=(!(q || b)) := e.gates 0

/-- The unbounded part has every finite content at arbitrarily late
zero tests. No test reads those higher digits. -/
theorem Loaded.higher (e : Loaded x q b) (h : Rays x 1 r) (n lower : Nat)
    (w : Arithmetic.Tape) :
    ∃ k, lower≤k ∧
      (∀ j, j<n → Ruler.frame x (248+256*k) (r (8+j))=w j) ∧
      Ruler.frame x (248+256*k) 4=(!(q && b)) ∧
      Ruler.frame x (248+256*k) 3=(q ^^ b) ∧
      Ruler.frame x (249+256*k) 3=(!(q || b)) := by
  let k := find x 1 r 8 248 w n+2^n*lower
  have l : lower≤2^n*lower := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  obtain ⟨a,c,d,f,_,g⟩ := e.gates k
  exact ⟨k,by unfold k;omega,h.appears 8 248 n lower w,d.trans a,f.trans c,g⟩

/-- With the phase high the eastern guard is low. At each later
64-tick visit the actual NAND register alone drives the XOR target. -/
theorem Loaded.unmasked (e : Loaded x true b) (h : Rays x 1 r) :
    Gate x r 6 248 ∧ polarity x r 6 248=false ∧
    ∀ m, Ruler.frame x (249+64*m) 3=(Ruler.frame x (248+64*m) 3 ^^ Ruler.frame x (1+64*m) 4) := by
  have a : r 6=4 := e.addresses h ⟨6,by decide⟩
  have c : r 7=3 := e.addresses h ⟨7,by decide⟩
  have u (t : Nat) : Ruler.frame x (t+64) 4=(!Ruler.frame x t 4) := by
    have v := h.flip 6 t
    rw [a] at v
    exact v
  have z (m : Nat) : Ruler.frame x (248+64*m) 5=false := by
    have v : r 6<5 := by omega
    exact (h.right 6 248 m v).trans (e.gates 0).2.2.2.2.1
  have copy (m : Nat) : Ruler.frame x (248+64*m) 4=Ruler.frame x (1+64*m) 4 := by
    induction m with
    | zero => exact (e.gates 0).2.2.1
    | succ m ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc,u,u,ih]
  have g : Gate x r 6 248 := by
    change control x (r 7) 248≠control x (r 7) (248+64)
    have v := z 1
    rw [Nat.mul_one] at v
    have l : Ruler.frame x 248 5=false := z 0
    rw [c,control,control,show (3:Int)+1=4 by decide,show (3:Int)+2=5 by decide,u 248,v,l]
    simp
  refine ⟨g,g.direct h (.inl (by change r 6=r 7+1;omega)),?_⟩
  intro m
  rw [show 249+64*m=248+64*m+1 by omega,tick,control,show (3:Int)+1=4 by decide,
    show (3:Int)+2=5 by decide,z,copy,Bool.or_false]

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake
