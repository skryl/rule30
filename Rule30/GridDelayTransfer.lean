import Rule30.GridDelayTrace
import Rule30.ForwardLoomEscortBack

/-!
Every bit of a completed writer passes into a region that held a
common idle pattern. We compare physical snapshots at one ordinary
tick, independent of the generated word. No timing samples are
needed to distinguish the retained states.
-/
namespace Rule30.Grid.DelayWord
open ForwardLoom ForwardLoom.Weave
open Ruler (frame)

def atCut (x : Row) (j : Int) : Row := fun i => x (j+i)

theorem shifted (x : Row) (j i : Int) (t : Nat) :
    run (atCut x j) t i=run x t (j+i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih,show j+(i-1)=j+i-1 by omega,Int.add_assoc]

def localRow (x : Word) (g : Nat) (es : List Edit) (u : Word) :=
  atCut (install x g es u) (cutoff x g es u)

def Agree (n g : Nat) (a b : Row) :=
  ∀ i : Int, -104895*(guard n g : Int)≤i → i<0 → a i=b i

theorem local_passage (x : Word) (g : Nat) (es : List Edit) (u : Word) (i : Nat)
    (hi : i≤guard x.length g) :
    Signal (localRow x g es u) (-104895*↑i)
      (phase0 x.length+2457*i) (entered x+80163*i) false := by
  have h := passage x g es u i hi
  simp only [localRow,Signal,frame,shifted,Int.sub_eq_add_neg,Int.neg_mul,Int.add_assoc] at *
  exact h

theorem translated {x : Row} {j : Int} {p : Nat} {bs : List Block}
    (h : Cold x j p bs) : Cold (atCut x j) 0 p bs := by
  suffices ∀ k, Cold (atCut x k) (j-k) p bs by simpa using this j
  intro k
  induction bs generalizing j p with
  | nil => trivial
  | cons b bs ih =>
    rw [Cold] at h ⊢
    constructor
    · intro i hi
      rw [atCut,show k+(j-k-↑(span b)+↑i)=j-↑(span b)+↑i by omega]
      exact h.1 i hi
    rw [show j-k-↑(span b)=j-↑(span b)-k by omega]
    exact ih h.2

theorem suffix {x : Row} {j : Int} {p : Nat} {as bs : List Block}
    (h : Cold x j p (as++bs)) :
    Cold x (j-↑(width as)) (p+offset as) bs := by
  induction as generalizing j p with
  | nil => simpa only [width,offset,Int.natCast_zero,Int.sub_zero,Nat.add_zero]
  | cons b as ih =>
    rw [List.cons_append,Cold] at h
    rw [width,offset,←Nat.add_assoc,show j-↑(span b+width as)=j-↑(span b)-↑(width as) by omega]
    exact ih h.2

theorem idle (x : Word) (g : Nat) (es : List Edit) (u : Word) :
    Cold (localRow x g es u) 0 (17+phase0 x.length) (blocks (tests true (guard x.length g))) := by
  have h : Cold (install x g es u) (Scale.start (script x g es u)) 17
      (Scale.wire (script x g es u) (bound es u)) := (Balance.ready ..).1.1
  have b : Scale.wire (script x g es u) (bound es u)=
      blocks (write true 1 x) ++ (blocks (tests true (guard x.length g)) ++
        Scale.wire (modify es++ask 1 u) (bound es u)) := by
    rw [script,after,List.append_assoc,split,split]
  rw [b] at h
  have a := suffix h
  obtain ⟨l,r⟩ := geometry true 1 x
  have s : width (blocks (write true 1 x))=size x.length ∧
      offset (blocks (write true 1 x))=phase0 x.length := by
    rw [(block_lengths ..).1,(block_lengths ..).2,spanOf,phaseOf,l,r,Nat.one_mul,size,phase0]
    exact ⟨by omega,by omega⟩
  rw [s.1,s.2] at a
  exact translated (prefix_cold a)

theorem initially {x y : Word} (h : x.length=y.length) (g : Nat)
    (es fs : List Edit) (u v : Word) :
    Agree x.length g (localRow x g es u) (localRow y g fs v) := by
  have a := idle x g es u
  have b := idle y g fs v
  rw [←h] at b
  intro i l r
  apply Escort.agreement a b i _ r
  have z := (sample true false (guard x.length g)).2.2
  rw [(block_lengths ..).1,spanOf,z.1,z.2]
  omega

/-- First guaranteed tick of complete transfer into the idle region. -/
def start (n : Nat) := baseTime n+918*limit n+80163*(4*limit n+18)
def live (n g t : Nat) := start n≤t ∧ t≤start n+80163*g

theorem nearby (x : Word) {g t : Nat} (h : live x.length g t) :
    ∃ i, i≤guard x.length g ∧ t≤entered x+80163*i ∧ entered x+80163*i<t+80163 ∧
      t+160326<104895*i := by
  have l := large x.length
  have z := number_bound x
  refine ⟨(t-entered x+80162)/80163,?_⟩
  unfold live start baseTime at h
  unfold guard entered baseTime
  omega

theorem different {x y : Word} (h : x.length=y.length) (d : number x<number y)
    {g t : Nat} (a : live x.length g t) (es fs : List Edit) (u v : Word) :
    ¬Agree x.length g (run (localRow x g es u) t) (run (localRow y g fs v) t) := by
  obtain ⟨i,j,l,r,z⟩ := nearby x a
  have p := local_passage x g es u i j
  have q := local_passage y g fs v i (by rwa [←h])
  have b : entered x+80163*i<entered y+80163*i := by unfold entered;rw [h];omega
  have f := q.1 _ b
  rw [←h,p.2.1] at f
  have k := p.2.2.1
  intro e
  let t' := entered x+80163*i
  have c : frame (localRow x g es u) t' (-104895*↑i) =
      frame (localRow y g fs v) t' (-104895*↑i) := by
    rw [frame,frame,show t'=t+(t'-t) by unfold t';omega,run_add,run_add]
    apply light_cone
    intro m lo hi
    exact e m (by unfold t' at *;omega) (by unfold t' at *;omega)
  exact Bool.false_ne_true (k.symm.trans (c.trans f))

/-- Every pair of different words is physically distinct at every tick
of the retention interval, even with independent updates and queries. -/
theorem retained {x y : Word} (h : x.length=y.length) {g t : Nat}
    (a : live x.length g t) (es fs : List Edit) (u v : Word)
    (e : Agree x.length g (run (localRow x g es u) t) (run (localRow y g fs v) t)) :
    x=y := by
  rcases Nat.lt_trichotomy (number x) (number y) with r|r|r
  · exact False.elim (different h r a es fs u v e)
  · exact (number_injective h).mp r
  have b := different h.symm r (g:=g) (t:=t) (by rwa [←h]) fs es v u
  rw [←h] at b
  exact False.elim (b fun i l z => (e i l z).symm)

end Rule30.Grid.DelayWord
