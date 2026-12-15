import Rule30.DoubleLiveLadderSim

/-!
Physical walks. Concatenating two trips between zero flags adds
two to the next register total. The same installed row therefore
visits arbitrarily large values of both registers on an odd run.
-/
namespace Rule30.Two.Ladder
open Ruler (frame)
open Double.Live (detector)
open LiveCycle (Front delay enabled)

inductive Walk (r : Nat → Int) (x : Row) (i : Nat) : Nat → Nat → Nat → Prop
  | start : Walk r x i 0 i 0
  | next {t j k u l : Nat} (prior : Walk r x i t j k)
      (route : Route r (beat x t) j l u) : Walk r x i (t+u) l (k+1)

variable {x : Row} {r : Nat → Int} {i j k l m n t u : Nat} {o : Bool}

theorem Walk.chain (h : Walk r x i t j k) (g : Walk r (beat x t) j u l m) :
    Walk r x i (t+u) l (k+m) := by
  induction g with
  | start => exact h
  | next a z ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc]
    exact ih.next (by rw [combine];exact z)

private theorem successor (c : Config PC) (a : Nat) :
    iterateSource (step program) c (a+1)=step program (iterateSource (step program) c a) := by
  induction a generalizing c with
  | zero => rfl
  | succ a ih => exact ih _

theorem Walk.law (h : Walk r x i t j k) (a : Ready r x i) :
    k≤t ∧ Ready r (beat x t) j ∧
      read r j (beat x t)=iterateSource (step program) (read r i x) k := by
  induction h with
  | start => rw [beat_zero];exact ⟨Nat.le_refl _,a,rfl⟩
  | next p g ih =>
    obtain ⟨b,d,e⟩ := ih.2.1.law g
    have := ih.1
    rw [combine,successor,e,ih.2.2]
    exact ⟨by omega,d,rfl⟩

theorem Window.sweep (h : Window r x i n o k) :
    Walk r x i k i k ∧ Window r (beat x k) i n o 0 := by
  induction k generalizing x with
  | zero => exact ⟨.start,by rw [beat_zero];exact h⟩
  | succ k ih =>
    obtain ⟨g,e⟩ := ih h.move
    have a : Walk r x i 1 i 1 := Walk.next .start (by
      rw [beat_zero,Route,h.raw.zero.1,if_neg (by simp)];exact ⟨rfl,rfl⟩)
    rw [Nat.add_comm k 1,combine]
    exact ⟨a.chain g,e⟩

theorem Window.returning (h : Window r x i n true (high n)) :
    Walk r x i (high n+(P i-2*n)) i (high n+1) ∧
      Window r (beat x (high n+(P i-2*n))) i n false (2*n) := by
  obtain ⟨g,e⟩ := h.sweep
  have u := e.mass.readback e.room
  rw [show horizon i true 0=P i by simp [horizon]] at u
  exact ⟨g.next (by simp [Route,e.raw.zero.1,e.raw.raw,u]),by rw [combine];exact e.reverse.2.1⟩

theorem Window.cycle (h : Window r x i n true (high n)) :
    ∃ j t, i<j ∧ Walk r x i t j (4*n+4) ∧
      Window r (beat x t) j (n+2) true (high (n+2)) := by
  obtain ⟨g,e⟩ := h.returning
  obtain ⟨p,u⟩ := e.sweep
  have w := g.chain p
  rw [←combine] at u
  obtain ⟨j,t,a⟩ := u.rise.2.2
  have route : Route r (beat x (high n+(P i-2*n)+2*n)) i j t := by
    simpa [Route,u.raw.zero.1,u.raw.raw,u.rise.2.1] using a
  have b := w.next route
  rw [show high n+1+2*n+1=4*n+4 by unfold high;omega] at b
  refine ⟨j,_,a.1,b,?_⟩
  rw [combine]
  exact a.2.2.2.open (u.field.after _) (by omega) (by have := h.odd;omega)

theorem Window.runs (h : Window r x i n true (high n)) (a : Nat) :
    ∃ j t k, i+a≤j ∧ Walk r x i t j k ∧
      Window r (beat x t) j (n+2*a) true (high (n+2*a)) := by
  induction a with
  | zero => exact ⟨i,0,0,Nat.le_refl _,.start,by simpa only [beat_zero,Nat.mul_zero]⟩
  | succ a ih =>
    obtain ⟨j,t,k,b,w,q⟩ := ih
    obtain ⟨l,u,c,g,e⟩ := q.cycle
    refine ⟨l,_,_,by omega,w.chain g,?_⟩
    rw [combine,show n+2*(a+1)=n+2*a+2 by omega]
    exact e

theorem terminal (i j : Nat) :
    Transfer.control (run (install i j) (delay i j))=
      (if Transfer.odd (i+j) then .grow else .stop) := by
  have f : Front ⟨.back (Transfer.odd (i+j)),i+j,0⟩
      (run (baseline i j) (64*Transfer.last i j+2)) := by
    apply Front.carry (original i j) (Transfer.initial i j)
    have g := Transfer.Rel.back i j (i+j) (Nat.le_refl _)
    rw [Nat.sub_self,Transfer.launch,←run_add] at g
    exact g
  have e := f.advance (by simp) (by simp [LiveCycle.early,LiveCycle.entry,stopped,LiveCycle.program])
  have a : (Transfer.cue (run (baseline i j) (64*Transfer.last i j+2))).2=57 := by
    rw [Transfer.cue,f.label]
    have m : run (baseline i j) (64*Transfer.last i j+2) (-121)=
        (Transfer.odd (i+j) ^^ decide (0<0)) := f.test
    rw [m]
    cases Transfer.odd (i+j) <;> rfl
  have g := e.2.1.label
  rw [a,←run_add,show 64*Transfer.last i j+2+57=delay i j by unfold delay;omega] at g
  rw [Transfer.control,retained _ _ _ _ (by unfold endTime delay Transfer.last;omega),
    retained _ _ _ _ (by unfold endTime delay Transfer.last;omega),
    retained _ _ _ _ (by unfold endTime delay Transfer.last;omega),
    retained _ _ _ _ (by unfold endTime delay Transfer.last;omega)]
  exact g

theorem decision (i j : Nat) :
    let x := run (install i j) (delay i j)
    (enabled x ↔ (i+j)%2=1) ∧ ((detector false).fires x ↔ ¬enabled x) := by
  dsimp only
  simp [enabled,terminal,Transfer.odd,fires];omega


def start (i j : Nat) := frame (install i j) (delay i j)

theorem physical (i j t : Nat) :
    beat (start i j) t=frame (install i j) (delay i j+310*t) := by
  rw [beat,start,Ruler.add]

theorem unbounded (i j : Nat) (b : (i+j)%2=1) :
    ∃ r l u, Raise r (start i j) 0 (i+j+2) l u ∧
      ∀ a : Nat, ∃ w t k,
        let n := i+j+2+2*a
        let x := beat (start i j) u
        l+a≤w ∧ Walk r x l t w k ∧
          read r w (beat x t)=⟨.boost,i+j+2*a,0⟩ ∧
          Walk r x l (t+high n) w (k+high n) ∧
          read r w (beat x (t+high n))=⟨.drain,0,n⟩ ∧
          flag (beat x (t+high n)) (r w)=true ∧
          Walk r x l (t+(high n+(P w-2*n)+2*n)) w (k+(high n+1+2*n)) ∧
          read r w (beat x (t+(high n+(P w-2*n)+2*n)))=⟨.back true,n,0⟩ ∧
          flag (beat x (t+(high n+(P w-2*n)+2*n))) (r w)=true := by
  obtain ⟨r,q⟩ := (tail i j).launch (delay i j)
  rw [←encoded] at q
  obtain ⟨l,u,g⟩ := q.raise (i+j+2) 0 (by omega) (by omega)
  have ready := g.2.2.2.open (q.after _) (by omega) (by omega)
  refine ⟨r,l,u,g,fun a => ?_⟩
  obtain ⟨w,t,k,p,h,f⟩ := ready.runs a
  obtain ⟨e,v⟩ := f.sweep
  obtain ⟨y,z⟩ := f.returning
  obtain ⟨c,d⟩ := z.sweep
  rw [←combine] at d
  dsimp only
  unfold start
  exact ⟨w,t,k,p,h,by rw [f.readback,entry,show i+j+2+2*a-2=i+j+2*a by omega],
    h.chain e,by rw [combine,v.readback,empty_X],by rw [combine,v.raw.zero.1];rfl,
    h.chain (y.chain c),by rw [combine,d.readback,empty_Y d.odd],by rw [combine,d.raw.zero.1];rfl⟩

end Rule30.Two.Ladder
