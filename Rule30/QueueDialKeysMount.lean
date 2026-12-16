import Rule30.QueueDialKeys

/-! Identify every raw cascade wire in the full shifted preset,
and transport a diagnostic there across the protected half-line. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Keys
open Compass.Pulse (Word)
open QueueVeto
open CyclicScan
open Ruler (frame)

variable (q : Fold.Request)

def mounted := Fold.delta q+Fold.buildAt q=Frontier.beginAt q.w q.b
def wait := Frontier.ready q.w.length
def gap := Frontier.flight q.w.length
def home := Fold.point Frontier.fixed q (Fold.buildAt q) 0
def axis := home q+↑(wait q)
def clean := run (Fold.start Frontier.fixed q)
def trial (s : Nat) (i : Int) (t : Nat) :=
  if t<Fold.buildAt q+s then clean q t else
    run (Copper.flip (clean q (Fold.buildAt q+s)) (home q+i)) (t-(Fold.buildAt q+s))

theorem longer : 2*wait q<gap q := by
  have h := Frontier.smallReady q.w.length
  rw [wait,gap,Frontier.flight,Frontier.twice];omega

variable {q} (h : mounted q)
include h

theorem timing :
    Fold.buildAt q+wait q=Fold.release q ∧
    Fold.release q+gap q=Fold.contact Frontier.fixed q ∧
    axis q=Fold.port q+↑(gap q) := by
  have f : (Frontier.fixed q.w q.b).tick=Frontier.base q.w q.b+gap q := rfl
  have k := Fold.contactDate Frontier.fixed q
  rw [f,Frontier.base] at k
  unfold mounted at h
  have d : Frontier.point Frontier.fixed q.w q.b (Frontier.base q.w q.b+gap q) (-2*↑(gap q))=
      Frontier.origin q.w.length := Frontier.align Frontier.fixed q.w q.b
  unfold axis home Fold.port Fold.point Frontier.point Fold.release Frontier.base wait at *
  omega

theorem raw (s : Nat) (i : Int) (l : -2*↑(gap q)+↑s≤i) :
    clean q (Fold.buildAt q+s) (home q+i)=run (Frontier.train q.w q.b) s i := by
  rw [clean,run_add,←Copper.translate]
  apply light_cone
  intro j low _
  have a : (Frontier.fixed q.w q.b).ray≤j := by
    change -2*↑(gap q)≤j
    omega
  rw [Copper.place,show home q+j=Fold.point Frontier.fixed q (Fold.buildAt q) j by
    unfold home Fold.point Frontier.point;omega]
  unfold mounted at h
  rw [Fold.physical,Fold.clock,Fold.slideAt,h,Frontier.read,
    Ruler.same (Frontier.retains Frontier.fixed q.w q.b) _ _ a,Frontier.installed]

theorem pulse {s : Nat} {i : Int} (e : effective q.w q.b s i)
    (j : Int) (a : -2*↑(gap q)+↑(wait q)≤j) :
    trial q s i (Fold.release q) (home q+j)=fired q.w q.b s i j := by
  have z : s≤wait q := e.1
  rw [trial,←(timing h).1,if_neg (by omega),Nat.add_sub_add_left,←Copper.translate]
  apply light_cone
  intro k low _
  have g := raw h s k (by omega)
  simp only [Copper.place,Copper.flip,copy,Int.add_right_inj,g]

theorem beyond {s : Nat} {i : Int} (e : effective q.w q.b s i)
    (t : Nat) (l : t≤Fold.release q) (j : Int) (a : j<home q-↑(wait q)) :
    trial q s i t j=clean q t j := by
  rw [trial]
  split
  · rfl
  rename_i p
  conv => rhs;rw [clean,show t=(Fold.buildAt q+s)+(t-(Fold.buildAt q+s)) by omega,run_add]
  apply light_cone
  intro k _ hi
  have := e.2.1
  have := (timing h).1
  rw [Copper.flip,if_neg (by omega)];rfl

theorem launch {s : Nat} {i : Int} (e : effective q.w q.b s i) :
    (∀j<axis q,trial q s i (Fold.release q) j=clean q (Fold.release q) j) ∧
    (∀j≥axis q-2*↑(gap q), j<axis q → trial q s i (Fold.release q) j=false) ∧
    trial q s i (Fold.release q) (axis q)= !Fold.result q := by
  have a (j : Int) (l : axis q-2*↑(gap q)≤j) (u : j<axis q) :
      trial q s i (Fold.release q) j=false := by
    rw [show j=home q+(j-home q) by omega,pulse h e _ (by unfold axis at l;omega)]
    exact e.2.2.1 _ (by change j-home q<↑(wait q);unfold axis at u;omega)
  refine ⟨?_,a,?_⟩
  · intro j u
    by_cases l : axis q-2*↑(gap q)≤j
    · rw [a j l u,←(timing h).1,show j=home q+(j-home q) by omega,raw h _ _ (by unfold axis at l;omega)]
      have g := (Frontier.release q.w q.b).1 (j-axis q) (by omega)
      rw [Frontier.pulse,frame,
        show j-axis q+↑(Frontier.ready q.w.length)=j-home q by unfold axis wait;omega] at g
      exact g.symm
    apply beyond h e _ (Nat.le_refl _)
    have := longer q
    unfold axis at l
    omega
  rw [axis,pulse h e _ (by omega)]
  exact e.2.2.2

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Keys
