import Rule30.DoubleLiveLadderAlarm

/-!
An ordinary two-counter program with eight running labels. The first return
has a stationary physical exit and the subsequent transfers use
the unbounded ladder. Every admitted route is read from the same
unmodified Rule 30 orbit.
-/
namespace Rule30.Two.Ladder
open Ruler (frame add front)
open LiveCycle (Front mass remain view Quiet delay)
open Double.Live (detector)

theorem Tail.launch {x : Row} {d : Int} (h : Tail x d) (t : Nat) :
    ∃ r, Field r (frame x t) := by
  obtain ⟨r,v⟩ := h.rays
  refine ⟨r,?_,?_⟩
  · intro i
    rw [←add,Nat.add_comm,add]
    exact front (v i) t
  intro m
  refine ⟨(r 0-d).toNat+620*m+2*t,?_⟩
  intro i a k b
  have q := v.upper i
  rw [beat,←add,Nat.add_comm,add]
  apply light_cone
  intro j _ u
  have e := h.west_at (310*k) j (by omega)
  change beat x k j=beat (wall d) k j at e
  change beat x k j=x j
  rw [e,wall_return]
  exact (h.west _ (by omega)).symm

def entryPC : Transfer.PC → PC
  | .drain => .drain
  | .addY => .addY
  | .back b => .back b
  | .addX b => .addX b
  | .grow => .boost
  | .stop => .stop

def early (s : Config Transfer.PC) : Config PC := ⟨entryPC s.pc,s.x,s.y⟩

theorem project (s : Config Transfer.PC) (a : s.pc≠.grow) :
    step program (early s)=early (step Transfer.program s) := by
  obtain ⟨pc,x,y⟩ := s
  cases pc <;> simp [early,entryPC,step,program,Transfer.program] at a ⊢
  all_goals split <;> first | rfl | contradiction | cases ‹Bool› <;> rfl

theorem stops (s : Config Transfer.PC) :
    stopped program (early s) ↔ stopped LiveCycle.program (LiveCycle.early s) := by
  obtain ⟨pc,x,y⟩ := s
  cases pc <;> simp [early,entryPC,stopped,program,LiveCycle.program,
    LiveCycle.early,LiveCycle.entry]

def Copy (s : Config Transfer.PC) (x : Row) :=
  ∃ y, Front s y ∧ ∀ j : Int, -(remain s:Int)-121≤j → x j=y j

def Loaded (s : Config Transfer.PC) (x : Row) :=
  ∃ r p, Field r (view (run x (remain s)) p)

inductive Rel : Config PC → Row → Prop
  | enter {s : Config Transfer.PC} {x : Row} (a : s.pc≠.grow) (h : Copy s x)
      (w : Loaded s x) (q : mass s%2=1 → Quiet x) : Rel (early s) x
  | move {r : Nat → Int} {x : Row} {i : Nat} {p : Int}
      (h : Ready r (view x p) i) (q : Quiet x) : Rel (read r i (view x p)) x

variable {s : Config Transfer.PC} {x : Row} {p : Int} {r : Nat → Int} {i j t : Nat}

theorem Copy.label (h : Copy s x) : Transfer.control x=s.pc := by
  obtain ⟨y,f,e⟩ := h
  rw [← f.label,Transfer.control,Transfer.control,e _ (by omega),e _ (by omega),
    e _ (by omega),e _ (by omega)]

theorem Copy.test (h : Copy s x) :
    match s.pc with
    | .drain => x (-121)=decide (s.x=0)
    | .back b => x (-121)=(b ^^ decide (0<s.y))
    | _ => True := by
  obtain ⟨y,f,e⟩ := h
  rw [e _ (by omega)]
  exact f.test

theorem Copy.advance (h : Copy s x) (a : s.pc≠.grow) (g : ¬stopped program (early s)) :
    let v := step Transfer.program s
    let d := (Transfer.cue x).2
    0<d ∧ Copy v (run x d) ∧ (∀ t<d, ¬(detector false).fires (run x t)) ∧
      mass v=mass s ∧ remain s=d+remain v ∧ (v.pc=.grow → mass s%2=1 ∧ v.y=0) := by
  have l := h.label
  obtain ⟨y,f,e⟩ := h
  have eq : Transfer.cue x=Transfer.cue y := by
    rw [Transfer.cue,Transfer.cue,l,f.label,e _ (by omega)]
  dsimp only
  rw [eq]
  obtain ⟨z,n,u,m,w,b⟩ := f.advance a (fun c => g ((stops s).mpr c))
  refine ⟨z,⟨_,n,?_⟩,?_,m,w,b⟩
  · intro j q
    exact light_cone (fun k p _ => e k (by omega))
  intro v l'
  rw [sheared (y:=run y v) (fun j q _ => light_cone (fun k p _ => e k (by omega)))]
  exact u v l'

theorem halt_signal {c : Config PC} (h : Rel c x) :
    (detector false).fires x ↔ stopped program c := by
  cases h with
  | enter a h _ _ =>
    obtain ⟨y,f,e⟩ := h
    rw [sheared (y:=y) (fun j l _ => e j (by omega)),f.halt,stops]
  | move h q => exact iff_of_false (q 0) h.running

theorem moving (x : Row) (p : Int) (t : Nat) :
    view (run x (310*t)) (p+↑(310*t:Nat))=beat (view x p) t :=
  LiveCycle.Relay.translate _ _ _

theorem handoff (a : s.pc≠.grow) (h : Copy s x) (w : Loaded s x)
    (q : mass s%2=1 → Quiet x) (g : ¬stopped program (early s)) :
    ∃ d, 0<d ∧ Rel (step program (early s)) (run x d) ∧
      ∀ t<d, ¬(detector false).fires (run x t) := by
  let v := step Transfer.program s
  let d := (Transfer.cue x).2
  obtain ⟨pos,f,u,m,k,e⟩ := h.advance a g
  obtain ⟨r,p,w⟩ := w
  have w' : Field r (view (run (run x d) (remain v)) p) := by
    rw [←run_add,show d+remain v=remain s from k.symm];exact w
  rw [project s a]
  by_cases z : v.pc=.grow
  · have b : mass s%2=1 := (e z).1
    have y : v.y=0 := (e z).2
    have l : mass s=v.x := by rw [←m];change mass v=_;simp [mass,z,y]
    rw [show remain v=0 by simp [remain,z],run] at w'
    obtain ⟨j,t,c⟩ := w'.raise (mass s+2) 0 (by omega) (by omega)
    have ready := c.2.2.2.open (w'.after _) (by omega) (by omega)
    have readout : early v=read r j (beat (view (run x d) p) t) := by
      rw [ready.readback,entry,Nat.add_sub_cancel,l]
      simp [early,entryPC,z,y]
    change ∃ n, 0<n ∧ Rel (early v) (run x n) ∧ _
    refine ⟨d+310*t,Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _),?_,fun k _ => q b k⟩
    rw [readout,run_add,← moving]
    rw [←moving] at ready
    exact .move ⟨_,_,_,ready⟩ (((q b).after d).after _)
  exact ⟨d,pos,.enter z f ⟨r,p,w'⟩ (fun b => (q (m ▸ b)).after _),u⟩

theorem proceed (h : Ready r (view x p) i) (q : Quiet x) (u : Route r (view x p) i j t) :
    0<310*t ∧ Rel (step program (read r i (view x p))) (run x (310*t)) ∧
      ∀ s<310*t, ¬(detector false).fires (run x s) := by
  obtain ⟨pos,f,e⟩ := h.law u
  rw [← moving] at f e
  rw [←e]
  exact ⟨by omega,.move f (q.after _),fun s _ => q s⟩

def simulation : Realizes program (detector false) where
  Rel := Rel
  finish := by
    intro c x h g
    exact ⟨0,(halt_signal h).mpr g⟩
  advance := by
    intro c x h g
    cases h with
    | enter a h w q => exact handoff a h w q g
    | move h q =>
      obtain ⟨j,t,u⟩ := h.exists_route
      exact ⟨_,proceed h q u⟩

theorem align (y : Row) (t : Nat) : view (run y t) ↑t=frame y t := by
  funext k
  rw [view,frame,Int.add_comm]

theorem valid (i j : Nat) : simulation.Rel ⟨.drain,i,j⟩ (install i j) := by
  let s : Config Transfer.PC := ⟨.drain,i,j⟩
  have h : Front s (baseline i j) := .carry (t:=0) (original i j) (Transfer.initial i j)
    (.drain i j 0 (Nat.zero_le _))
  have c : remain s=delay i j := by simp only [s,remain,delay,Transfer.last];omega
  refine Rel.enter (by intro h;contradiction : s.pc≠.grow) ⟨_,h,?_⟩ ?_ ?_
  · intro k v
    exact retained i j 0 k (by unfold endTime;unfold delay Transfer.last at c;omega)
  · obtain ⟨r,q⟩ := (tail i j).launch (remain s)
    refine ⟨r,↑(remain s),?_⟩
    rw [encoded,align]
    exact q
  intro b u
  rw [fires]
  change (i+j)%2=1 at b
  omega

theorem correct (i j : Nat) :
    Halts (step program) (stopped program) ⟨.drain,i,j⟩ ↔
    (detector false).eventually (encoder.row (Transfer.input i j)) :=
  simulation.correct (valid i j)

theorem even (i j : Nat) :
    Halts (step program) (stopped program) ⟨.drain,i,j⟩ ↔ (i+j)%2=0 := by
  rw [show Halts _ _ _ ↔ (detector false).eventually (install i j) from correct i j]
  simp [Detector.eventually,fires]

end Rule30.Two.Ladder
