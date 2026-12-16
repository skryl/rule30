import Rule30.ForwardLoomHarvestSource

/-! The first ordinary 0001 stays behind all the older records.
Every further ordinary 0001 goes to its right. At the end of this
sweep the first packet is at the front. -/
namespace Rule30.ForwardLoom.Harvest
open Seam

inductive Visits : Word → Bool → Nat → Prop
  | nil : Visits [] true 0
  | snoc {u q n b} (h : Visits u q n) (e : hit q b=false) :
      Visits (u++[b]) (turn q b) (n+b.toNat)

def cost (u : Word) (n : Nat) := 2*(u.length+n)
def readTime (w u : Word) (n : Nat) := Harvest.age w+Harvest.cost u n
def transfer (q : Bool) (v : Word) (n : Nat) := entry q (v++[false]) n

theorem pending (q : Bool) (v : Word) (n : Nat) :
    transfer q v n=node q (records v++loop++pile n) := by
  rw [transfer,entry,records_train]

variable {u : Word} {q : Bool} {n : Nat} (h : Visits u q n)
include h

theorem Visits.fromStart (v : Word) :
    Path (entry true ((u++v)++[false]) 0) (Harvest.cost u n) (transfer q v n) := by
  induction h generalizing v with
  | nil =>
    exact ⟨rfl,by intro t l;simp [Harvest.cost] at l⟩
  | @snoc u q n c h e ih =>
    have a : Harvest.cost (u++[c]) (n+c.toNat)=Harvest.cost u n+Seam.cost c := by
      cases c <;> simp [Harvest.cost,Seam.cost] <;> omega
    rw [List.append_assoc u [c] v,List.singleton_append,a]
    exact (ih _).join (transition q c (v++[false]) n e)

theorem Visits.path (v : Word) :
    Path (Harvest.source (u++v)) (Harvest.readTime (u++v) u n)
      (node q (records v++loop++pile n)) := by
  rw [←pending]
  exact (ready _).join (h.fromStart v)

theorem Visits.head :
    let t := Harvest.readTime u u n
    Path (Harvest.source u) t (node q (loop++pile n)) ∧
    (after (Harvest.source u) t).tape.take 4=loop ∧
    issued (after (Harvest.source u) (t+3))=if q then [true,true] else loop := by
  have e := h.path []
  rw [List.append_nil] at e
  refine ⟨e,?_,?_⟩
  · rw [e.same];rfl
  rw [Seam.combine,e.same]
  cases q <;> simp [after,iterateSource,node,phase,CTS.next,program,issued,loop,records] <;> decide

theorem Visits.offset (v : Word) :
    report true (u++v)=(report q v).map (fun i => u.length+i) := by
  unfold report
  induction h generalizing v with
  | nil => simp
  | @snoc u q n b h e ih =>
    rw [List.append_assoc u [b] v,List.singleton_append,ih,List.cons_append,first,
      if_neg (by simp [e]),List.length_append,List.length_singleton]
    cases first (turn q b) (v++[false]) <;> simp <;> omega

omit h

theorem Visits.active (g : Visits u true n) : report true u=some (u.length+1) := by
  have a := g.offset []
  rw [List.append_nil] at a
  exact a

theorem Visits.inactive (g : Visits u false n) : report true u=none := by
  have a := g.offset []
  rw [List.append_nil] at a
  exact a

theorem Visits.mark (g : Visits u true n) :
    First (Harvest.source u) (Harvest.readTime u u n+3) := by
  refine ⟨g.head.2.2,?_⟩
  intro j l
  by_cases a : j<Harvest.readTime u u n
  · exact g.head.1.clear j a
  obtain ⟨k,b,rfl⟩ : ∃k,k<3 ∧ j=Harvest.readTime u u n+k :=
    ⟨j-Harvest.readTime u u n,by omega,by omega⟩
  rw [combine,g.head.1.same]
  match k with
  | 0 | 1 | 2 => exact (show ([] : Word)≠[true,true] by decide)
  | _+3 => omega

theorem Visits.continueAt (g : Visits u false n) (k : Nat) :
    let t := Harvest.readTime u u n+4*k
    after (Harvest.source u) t=repeatAt n ∧
      issued (after (Harvest.source u) (t+3))=loop := by
  dsimp only
  rw [combine _ (Harvest.readTime u u n+4*k),combine _ (Harvest.readTime u u n),g.head.1.same,←Seam.expose]
  rw [show node false (pile (n+1))=repeatAt n from rfl,(tail_command _ k).1]
  exact ⟨rfl,(repeats n).2⟩

end Rule30.ForwardLoom.Harvest
