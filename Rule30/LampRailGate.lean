import Rule30.LampRailCheck
import Rule30.LampHopWrite

/-!
The stationary opening test omits both inputs. On a tested row,
site one and site five write their XOR to site three in two ticks.
The permit bit is a function of the phase, the second input and
four more cells. It selects which XOR writes are used.
-/
namespace Rule30.Quick.LampRail
open LampTwice (Output)
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 11000

def openAt (u : Row) (t : Nat) := phase t ∧ LampMiss.stamp u t ∧
  u 2=false ∧ u 3=false ∧ u 4=false

def armed (u : Row) (t : Nat) (b : Bool) :=
  (masks t b).testBit (key (u 6) (u 7) (u 8) (u 9))

def inputs (u : Row) (a b : Bool) := LampHop.set (LampHop.set u 1 a) 5 b
def receiver (u : Row) (a b c : Bool) := LampHop.set (run (inputs u a b) 2) 3 c
def trial (u : Row) (t : Nat) (a b c : Bool) := run (receiver u a b c) (5-t)

variable {u v : Row} {x t : Nat}

theorem localOpening (h : ∀ i∈[-6,-5,-4,2,3,4], u i=v i) :
    openAt u t ↔ openAt v t := by
  rw [openAt,openAt,LampMiss.stamp,LampMiss.stamp,h (-6) (by decide),h (-5) (by decide),
    h (-4) (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)]

theorem independent (u : Row) (t : Nat) (a b : Bool) :
    (openAt (inputs u a b) t ↔ openAt u t) ∧
      ∀ d, armed (inputs u a b) t d=armed u t d := by
  refine ⟨localOpening ?_,fun _ => rfl⟩
  intro i l
  simp at l
  rw [inputs,LampHop.set,if_neg (by omega),LampHop.set,if_neg (by omega)]

theorem joins (p : openAt u t) (a b : Bool) :
    let v := inputs u a b
    step v 2=a ∧ step v 3=false ∧ step v 4=b ∧ run v 2 3=(a ^^ b) := by
  obtain ⟨_,_,l,r,k⟩ := p
  let v := inputs u a b
  have e : step v 2=a := by
    change localRule a (u 2) (u 3)=a
    rw [l,r];cases a <;> rfl
  have f : step v 3=false := by
    change localRule (u 2) (u 3) (u 4)=false
    rw [l,r,k];rfl
  have g : step v 4=b := by
    change localRule (u 3) (u 4) b=b
    rw [r,k];cases b <;> rfl
  refine ⟨e,f,g,?_⟩
  change localRule (step v 2) (step v 3) (step v 4)=(a ^^ b)
  rw [e,f,g];rfl

theorem realInputs (u : Row) : inputs u (u 1) (u 5)=u := by
  rw [inputs,LampHop.keep,LampHop.keep]

theorem actual (p : openAt u t) :
    trial u t (u 1) (u 5) (u 1 ^^ u 5)=run u (7-t) := by
  have l : t≤5 := by have k := p.1;unfold phase at k;omega
  have m := (joins p (u 1) (u 5)).2.2.2
  rw [trial,receiver,←m,LampHop.keep,realInputs,←run_add,show 2+(5-t)=7-t by omega]

theorem setting (x t k : Nat) (b : Bool) :
    LampHop.set (state t x) (1+↑k) b=state t (put x k b) := by
  funext i
  by_cases q : i≤0
  · rw [LampHop.set,if_neg (by omega),left _ _ q,left _ _ q]
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [LampHop.set,right,right,written]
  split <;> split <;> first | rfl | omega

theorem path (l : phase t) (x : Nat) (a b c : Bool) :
    trial (state t x) t a b c=state 7 (pre x t a b c) := by
  unfold phase at l
  rw [trial,receiver,inputs,show (1:Int)=1+↑(0:Nat) by decide,setting,
    show (5:Int)=1+↑(4:Nat) by decide,setting,LampFifth.advance _ _ _ (by omega),
    show (3:Int)=1+↑(2:Nat) by decide,setting,LampFifth.advance _ _ _ (by omega),
    show t+2+(5-t)=7 by omega]
  rfl

theorem rejoin (p : openAt (state t x) t) (a b c : Bool) :
    let v := trial (state t x) t a b c
    step v=row (post x t a b c) ∧ Pace.Active (post x t a b c) ∧
      Output v ((armed (state t x) t b && c)=true) := by
  have z : blank x=true := by
    simp only [blank,Bool.and_eq_true,Bool.not_eq_true']
    exact ⟨⟨p.2.2.1,p.2.2.2.1⟩,p.2.2.2.2⟩
  have e := outputTable z p.1 a b c
  simp only [test,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at e
  obtain ⟨⟨f,g⟩,m⟩ := e
  have h := LampLag.active g
  let v := trial (state t x) t a b c
  have r : v=state 7 (pre x t a b c) := path p.1 x a b c
  have s : step v=row (post x t a b c) := by
    rw [r,one _ _ (fun _ => f)];rfl
  have k : (gate true).fires v := by
    rw [r,gate_iff,edge]
    have t' : (post x t a b c).testBit 0=true := h.2
    rw [post,Watched.tick_zero,localRule,f] at t'
    simp at t'
    exact ⟨rfl,f,t'⟩
  exact ⟨s,h,(LampTwice.output k s h).iff (by rw [m];rfl)⟩

structure Gate (u : Row) (t : Nat) : Prop where
  visible : openAt u t
  meet : ∀ a b, let v := inputs u a b
    step v 2=a ∧ step v 3=false ∧ step v 4=b ∧ run v 2 3=(a ^^ b)
  table : ∀ a b c, Output (trial u t a b c) ((armed u t b && c)=true)
  real : Output (run u (7-t)) ((armed u t (u 5) && (u 1 ^^ u 5))=true)
  continues : ∀ a b c, ∃ y, Pace.Active y ∧ step (trial u t a b c)=row y

theorem tested (p : openAt (state t x) t) : Gate (state t x) t := by
  let u := state t x
  have r := (rejoin p (u 1) (u 5) (u 1 ^^ u 5)).2.2
  rw [actual p] at r
  refine ⟨p,joins p,fun a b c => (rejoin p a b c).2.2,r,?_⟩
  intro a b c
  have z := rejoin p a b c
  exact ⟨_,z.2.1,z.1⟩

end Rule30.Quick.LampRail
