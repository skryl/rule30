import Rule30.FixedProgram

namespace Rule30.Latched
open Stationary Center Center.Cycle Center.Masks

variable {x : Row} {cs ds : List Bool} {b c : Bool} {t n a : Nat}
variable {os : List Op} {o : Op}

def Emits (x : Row) (cs : List Bool) :=
  ∀ j, ∀ h : j<cs.length, run x j 0=cs[j] ∧ Masked (run x j)

private theorem step_run (t : Nat) : run (step x) t=run x (t+1) := by
  rw [Nat.add_comm,run_add]
  rfl

theorem Emits.cons (h : Emits (step x) cs) (e : x 0=c) (m : Masked x) :
    Emits x (c::cs) := by
  rintro (_|j) hj
  · exact ⟨e,m⟩
  rw [←step_run,List.getElem_cons_succ]
  exact h _ _

theorem Emits.append (h : Emits x cs) (g : Emits (run x cs.length) ds) :
    Emits x (cs++ds) := by
  intro j hj
  rw [List.length_append] at hj
  by_cases lt : j<cs.length
  · rw [List.getElem_append_left lt]
    exact h j lt
  have e := g (j-cs.length) (by omega)
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_not_lt lt)] at e
  rw [List.getElem_append_right (Nat.le_of_not_lt lt)]
  exact e

theorem Program.skip (h : Program x cs) (m : ∀ j<n, Masked (run x j))
    (e : n≤cs.length) : Program (run x n) (cs.drop n) := by
  induction n generalizing x cs with
  | zero => simpa using h
  | succ n ih =>
    cases cs with
    | nil => simp at e
    | cons c cs =>
      rw [←step_run,List.drop_succ_cons]
      exact ih (h.advance (m 0 (by omega))) (by
        intro j hj
        rw [step_run]
        exact m _ (by omega)) (by simpa using e)

theorem Program.drive (h : Program x (o.pulse++ds)) : Drives x o := by
  intro j hj
  have len : o.pulse.length=o.ticks := List.length_ofFn
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have k := h.skip (n:=j) (by
      intro i hi
      rw [Masked,ih i hi (by omega)]
      cases o <;> simp only [Op.ticks] at hj <;>
        simp [Op.bit,show i≠3 ∨ i≠31 by omega] <;> omega)
      (by rw [List.length_append];omega)
    have e : j<(o.pulse++ds).length := by rw [List.length_append];omega
    rw [List.drop_eq_getElem_cons e] at k
    rw [k.head,List.getElem_append_left (by omega)]
    simp only [Op.pulse,List.getElem_ofFn]

theorem Program.consume (h : Program x (o.pulse++ds)) (v : Stationary.Ready x b) :
    Emits x o.pulse ∧ Program (run x o.pulse.length) ds ∧
      Stationary.Ready (run x o.pulse.length) (o.write b) := by
  have len : o.pulse.length=o.ticks := List.length_ofFn
  obtain ⟨v',m⟩ := v.execute h.drive
  have u : Emits x o.pulse := by
    intro i hi
    refine ⟨?_,(m i (by omega)).1⟩
    rw [h.drive _ (by omega)]
    simp only [Op.pulse,List.getElem_ofFn]
  have k := h.skip (n:=o.pulse.length) (fun i hi => (u i hi).2)
    (by rw [List.length_append];omega)
  rw [List.drop_left] at k
  exact ⟨u,k,by rw [len];exact v'⟩

def bridge : List Bool :=
  [true,true,true,false,true,true,true,false,true,true,true,true,true,false,
   true,true,true,false,true,true]

def guard (a : Nat) : List Bool → Nat
  | [] => a
  | c::cs => mask 13 c false &&& pre 13 c (guard a cs)

private theorem cutoff (h : Member x 0 13 a) {u : Nat} (e : a &&& u=a) :
    Member x 0 13 u := by
  have k : Member x 0 13 (a &&& u) := by rw [e];exact h
  rw [Member,Nat.testBit_and,Bool.and_eq_true] at k
  exact k.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem cross (v : Stationary.Ready x b) :
    Member x 0 13 (guard (target b) bridge) := by
  unfold Stationary.Ready at v
  apply cutoff v
  cases b <;> decide +kernel

theorem guarded (h : Program x cs) (v : Member x 0 13 (guard a cs)) :
    Emits x cs ∧ Program (run x cs.length) [] ∧ Member (run x cs.length) 0 13 a := by
  induction cs generalizing x with
  | nil => exact ⟨by intro j hj;simp at hj,h,v⟩
  | cons c cs ih =>
    rw [guard,Member,Nat.testBit_and,Bool.and_eq_true] at v
    have m : Masked x := by
      intro lo
      have z : Member x 0 13 (mask 13 (x 0) false) := by rw [h.head];exact v.1
      exact mask_ok (by decide) lo z
    have u : Member (step x) 0 13 (guard a cs) := by
      have k : Member x 0 13 (pre 13 (x 0) (guard a cs)) := by rw [h.head];exact v.2
      exact pre_step _ _ _ _ k
    obtain ⟨emit,p,g⟩ := ih (h.advance m) u
    rw [List.length_cons,←step_run]
    exact ⟨emit.cons h.head m,p,g⟩

def script (os : List Op) := signal os ++ bridge

theorem launch (h : Program x (script os)) (v : Stationary.Ready x b) :
    Emits x (script os) ∧ Ready (run x (script os).length) (result os b) 0 := by
  induction os generalizing x b with
  | nil =>
    obtain ⟨e,p,m⟩ := guarded h (cross v)
    exact ⟨e,enter p m⟩
  | cons o os ih =>
    rw [script,signal,List.append_assoc] at h
    obtain ⟨e,p,v'⟩ := h.consume v
    obtain ⟨g,r⟩ := ih p v'
    rw [script,signal,List.append_assoc,List.length_append,run_add]
    exact ⟨e.append g,r⟩


def bell : Detector := ⟨-6,[true,true,false,false,true,false,true,true],by decide⟩

private theorem bell_iff (x : Row) :
    bell.fires x ↔ x (-6)=true ∧ x (-5)=true ∧ x (-4)=false ∧ x (-3)=false ∧
      x (-2)=true ∧ x (-1)=false ∧ x 0=true ∧ x 1=true := by
  constructor
  · intro h
    exact ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩,h ⟨3,by decide⟩,
      h ⟨4,by decide⟩,h ⟨5,by decide⟩,h ⟨6,by decide⟩,h ⟨7,by decide⟩⟩
  · rintro ⟨a,b,c,d,e,f,g,h⟩ ⟨v,hv⟩
    change v<8 at hv
    match v with
    | 0 => exact a
    | 1 => exact b
    | 2 => exact c
    | 3 => exact d
    | 4 => exact e
    | 5 => exact f
    | 6 => exact g
    | 7 => exact h
    | _+8 => omega

private theorem bell_phase : ∀ j : Fin 17, ∀ b : Bool,
    (col 6 j.val=true ∧ col 5 j.val=true ∧ col 4 j.val=false ∧ col 3 j.val=false ∧
     col 2 j.val=true ∧ col 1 j.val=false ∧ col 0 j.val=true ∧ read (answer b) j.val=true)
    ↔ j.val=2 ∧ b=true := by decide +kernel

theorem Ready.bell (h : Ready x b t) :
    Latched.bell.fires x ↔ t%17=2 ∧ b=true := by
  have m (j : Nat) : col j t = col j (t%17) := by simp only [col,read,Nat.mod_mod]
  have e (j : Nat) := (h.1 j).trans (m j)
  have k : x 1=read (answer b) (t%17) := by rw [h.sample];simp only [read,Nat.mod_mod]
  rw [bell_iff]
  have e6 : x (-6)=col 6 (t%17) := e 6
  have e5 : x (-5)=col 5 (t%17) := e 5
  have e4 : x (-4)=col 4 (t%17) := e 4
  have e3 : x (-3)=col 3 (t%17) := e 3
  have e2 : x (-2)=col 2 (t%17) := e 2
  have e1 : x (-1)=col 1 (t%17) := e 1
  have e0 : x 0=col 0 (t%17) := e 0
  rw [e6,e5,e4,e3,e2,e1,e0,k]
  exact bell_phase ⟨t%17,by omega⟩ b

private def shadow : Nat → Row
  | 0 => fun i => decide (i= -6 ∨ i= -5 ∨ i= -2 ∨ i=0)
  | n+1 => fun i => if i=0 then shadow n (-1) ^^ shadow n 0 else step (shadow n) i

private theorem forced (h : bell.fires x) (s : ∀ j<6, Masked (run x j)) :
    run x 4 0=false ∧ run x 6 0=false := by
  have trail (j : Nat) (hj : j≤6) (i : Int) (lo : (j:Int)-6≤i) (hi : i≤0) :
      run x j i=shadow j i := by
    induction j generalizing i with
    | zero =>
      obtain ⟨a,b,c,d,e,f,g,_⟩ := (bell_iff x).mp h
      have k : i= -6 ∨ i= -5 ∨ i= -4 ∨ i= -3 ∨ i= -2 ∨ i= -1 ∨ i=0 := by omega
      rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    | succ j ih =>
      by_cases eq : i=0
      · subst i
        simp only [run,shadow,if_true]
        have a := s j (by omega)
        have m : (run x j 0 || run x j 1) = run x j 0 := by
          cases u : run x j 0
          · rw [a u]
            rfl
          rfl
        rw [step,localRule,show (0:Int)+1=1 by decide,m,
          ih (by omega) _ (by omega) (by omega),ih (by omega) _ (by omega) (by omega)]
        rfl
      simp only [run,shadow,if_neg eq]
      rw [step,step,ih (by omega) _ (by omega) (by omega),
        ih (by omega) _ (by omega) (by omega),ih (by omega) _ (by omega) (by omega)]
  rw [trail _ (by decide) _ (by decide) (by decide),trail _ (by decide) _ (by decide) (by decide)]
  decide +kernel

private def valAt (cs : List Bool) (j : Nat) := cs[j]?.getD true

private theorem early (os : List Op) : valAt (script os) 1=true := by
  cases os with
  | nil => rfl
  | cons o os => cases o with
    | flip => rfl
    | read v => cases v <;> rfl

private theorem separated (os : List Op) (t : Nat) :
    valAt (script os) t=false → valAt (script os) (t+2)=true := by
  induction os generalizing t with
  | nil =>
    by_cases lt : t<20
    · have v : ∀ j : Fin 20, valAt (script []) j.val=false →
          valAt (script []) (j.val+2)=true := by decide +kernel
      exact v ⟨t,lt⟩
    simp only [valAt,List.getElem?_eq_none (by change 20≤t;omega : (script []).length≤t)]
    simp
  | cons o os ih =>
    have len : o.pulse.length=o.ticks := List.length_ofFn
    have eq : script (o::os) = o.pulse++script os := by rw [script,signal,List.append_assoc];rfl
    rw [eq,valAt,valAt]
    by_cases lt : t<o.pulse.length
    · rw [List.getElem?_append_left lt,List.getElem?_eq_getElem lt]
      intro low
      simp only [Op.pulse,List.getElem_ofFn,Option.getD_some] at low
      have e : t+1=o.ticks := by
        rw [len] at lt
        cases o <;> simp [Op.bit] at low <;> simp [Op.ticks] at * <;> omega
      rw [List.getElem?_append_right (by omega),show t+2-o.pulse.length=1 by omega]
      exact early os
    rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
      show t+2-o.pulse.length=t-o.pulse.length+2 by omega]
    exact ih _

private theorem extended (e : Emits x cs) (r : Ready (run x cs.length) b 0)
    (lt : t<cs.length+6) : run x t 0=valAt cs t ∧ Masked (run x t) := by
  by_cases h : t<cs.length
  · rw [valAt,List.getElem?_eq_getElem h]
    exact e t h
  have all : ∀ j : Fin 6, col 0 j.val=true := by decide +kernel
  have u : run x t 0=true := by
    have v : run (run x cs.length) (t-cs.length) 0=col 0 (t-cs.length) :=
      (r.run _).1 0
    rw [←run_add,Nat.add_sub_of_le (by omega)] at v
    exact v.trans (all ⟨_,by omega⟩)
  simp [valAt,List.getElem?_eq_none (by omega : cs.length≤t),Masked,u]

theorem silent (e : Emits x (script os)) (r : Ready (run x (script os).length) b 0)
    (lt : t<(script os).length) : ¬bell.fires (run x t) := by
  intro hit
  obtain ⟨a,d⟩ := forced hit (by
    intro j hj
    rw [←run_add]
    exact (extended e r (by omega : t+j < _)).2)
  rw [←run_add,(extended e r (by omega : t+4 < _)).1] at a
  rw [←run_add,(extended e r (by omega : t+6 < _)).1] at d
  exact Bool.false_ne_true (d.symm.trans (separated os _ a))


theorem length (os : List Op) : (script os).length=ticks os+20 := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rw [script,signal,List.append_assoc,List.length_append]
    change o.pulse.length+(script os).length=_
    rw [ih,Op.pulse,List.length_ofFn,ticks,Nat.add_assoc]

/-- Read every intermediate register and resume with the same unread commands. -/
theorem prefix_read (p : List Op) (h : Program x (script (p++os)))
    (v : Stationary.Ready x b) :
    let y := run x (ticks p)
    Stationary.Ready y (result p b) ∧ y 1=result p b ∧ Program y (script os) := by
  dsimp only
  induction p generalizing x b with
  | nil => exact ⟨v,v.value,h⟩
  | cons o p ih =>
    rw [List.cons_append,script,signal,List.append_assoc] at h
    obtain ⟨_,q,r⟩ := h.consume v
    have u := ih q r
    rw [Op.pulse,List.length_ofFn] at u
    rw [ticks,run_add]
    exact u

/-- After the final command the stored bit is reported forever, or the
detector stays silent forever. The whole prefix is silent in either case. -/
theorem exact_time (h : Program x (script os)) (v : Stationary.Ready x b) (t : Nat) :
    bell.fires (run x t) ↔
      ticks os+20 ≤ t ∧ (t-(ticks os+20))%17=2 ∧ result os b=true := by
  obtain ⟨e,r⟩ := launch h v
  rw [←length]
  by_cases lt : t<(script os).length
  · simp [silent e r lt,Nat.not_le_of_gt lt]
  have m := (r.run (t-(script os).length)).bell
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_not_lt lt)] at m
  simpa [Nat.le_of_not_lt lt] using m

/-- The restored bit is sampled on the original cell in every later cycle. -/
theorem persists (h : Program x (script os)) (v : Stationary.Ready x b) (k : Nat) :
    run x (ticks os+20+17*k) 1=result os b := by
  have r := ((launch h v).2.run (17*k)).sample
  rw [←run_add,length,read,Nat.mul_mod_right] at r
  rw [r]
  cases result os b <;> rfl

def compile (f : List Bool → List Op) := loaded (fun w => script (f w))

/-- The left tail has period 816. The right tail is zero. The leading bit
is placed at site one. It is not used to compile the time program. -/
theorem controller (f : List Bool → List Op) (w : List Bool) (t : Nat) :
    bell.fires (run ((compile f).row w) t) ↔
      ticks (f w.tail)+20 ≤ t ∧ (t-(ticks (f w.tail)+20))%17=2 ∧
        result (f w.tail) (w.head?.getD false)=true :=
  exact_time (scheduled _ _) (stored _ _) _

theorem eventually (f : List Bool → List Op) (w : List Bool) :
    bell.eventually ((compile f).row w) ↔
      result (f w.tail) (w.head?.getD false)=true := by
  constructor
  · rintro ⟨t,ht⟩
    exact ((controller f w t).mp ht).2.2
  intro ht
  refine ⟨ticks (f w.tail)+22,(controller _ _ _).mpr ?_⟩
  exact ⟨by omega,by omega,ht⟩

end Rule30.Latched
