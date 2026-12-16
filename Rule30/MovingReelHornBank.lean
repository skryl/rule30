import Rule30.MovingReelHornDock

/-!
All original bits occur exactly once in an active bank. The odd
lane drives the result and the test. The even lane produces the
same three streams after a successful return.
-/
namespace Rule30.MovingReel.Horn
open HiddenTile.Ivy.Fifo (Word)
open Sieve (Ready field image Output one two three program odd result selected)
open DoubleRelay.Bobbin.Track (thin thin_at thin_tail thin_length)
open Bloom (Safe Patch)
open Gauge (heard)

def archive (v : Word) (y : Row) := field y 0 (thin v)
def bank (v : Word) (y : Row) := input (odd v) (cover (archive v y))
def landing (v : Word) (y : Row) := run (bank v y) (span (odd v)+253)

variable {z y : Row} {n i : Nat} {u v : Word}

theorem guard (v : Word) (a : Fresh y) : Safe (cover (archive v y)) :=
  (a.field 0 (thin v)).cover

theorem stored (v : Word) (a : Fresh y) : Fresh (bank v y) :=
  Fresh.input (guard _ a) _

theorem support (v : Word) (a : Fresh y) (p : Patch y n) :
    Patch (bank v y) (n+v.length+11) := by
  have h := Sieve.fieldPatch a.opened.1 p 0 (thin v)
  have q := (patch (a.opened.field 0 (thin v)) h).check
  apply (Sieve.fieldPatch (SafeOpen (guard v a).check).1 q 0 (odd v)).expand
  rw [odd,thin_length,thin_length,List.length_tail];omega

theorem signal (v : Word) (a : Fresh y) :
    heard (bank v y) (span (odd v)+163) (true∉odd v) := report _ (guard _ a)

theorem receive (v : Word) (a : Fresh y) :
    heard (bank v y) (span (odd v)+163) (¬Contact (bank v y) (result v).length) :=
  alarm _ (guard _ a)

theorem streams (a : Fresh y) (l : i<(result v).length) :
    (result v)[i]?=some (one (bank v y) i) ∧ Output (bank v y) i i (one (bank v y) i) := by
  simpa only [Nat.zero_add] using Live.render (w:=odd v) (n:=0) (.inl rfl)
    (SafeOpen (guard v a).check) l

theorem filters (a : Fresh y) {b : Bool} (g : (selected v)[i]?=some b) :
    let k := 4*i+2
    one (bank v y) k=b ∧ two (bank v y) k=b ∧ three (bank v y) k=b := by
  rw [selected,odd,thin_tail,Sieve.half,thin_at,show 2*(2*i+1)=4*i+2 by omega] at g
  have l : 4*i+2<(result v).length := by
    apply Nat.lt_of_not_ge;intro e
    rw [List.getElem?_eq_none e] at g;contradiction
  have q := streams a l
  have m := Option.some.inj (q.1.symm.trans g)
  dsimp only
  rw [q.2.2.1,q.2.2.2,m,decide_eq_true (by omega : (4*i+2)%2=0),
    decide_eq_true (by omega : (4*i+2)%4=2),Bool.and_true]
  exact ⟨rfl,rfl,rfl⟩

theorem detected (v : Word) (a : Fresh y) :
    Contact (bank v y) (result v).length ↔ true∈selected v := by
  constructor
  · rintro ⟨i,l,g⟩
    have d := streams a l
    rw [d.2.2.2,Bool.and_eq_true,decide_eq_true_iff] at g
    have h : (selected v)[i/4]?=some true := by
      rw [selected,odd,thin_tail,Sieve.half,thin_at,show 2*(2*(i/4)+1)=i by omega,d.1,g.1]
    exact List.mem_of_getElem? h
  intro h
  obtain ⟨i,e⟩ := List.mem_iff_getElem?.mp h
  have q := filters a e
  refine ⟨4*i+2,?_,q.2.2⟩
  rw [selected,odd,thin_tail,Sieve.half,thin_at,show 2*(2*i+1)=4*i+2 by omega] at e
  apply Nat.lt_of_not_ge;intro l
  rw [List.getElem?_eq_none l] at e;contradiction

theorem returned (a : Fresh y) (h : true∈odd v) : Ready (landing v y) (archive v y) := by
  have p := guard v a
  have d := Live.mark (w:=odd v) (n:=0) (.inl rfl) (SafeOpen p.check) h
  rw [landing,show span (odd v)+253=span (odd v)+143+110 by omega,run_add,run_add]
  exact advance (Bloom.test d p.clear).1 (a.opened.field _ _)

theorem later (a : Fresh y) (h : true∈odd v) :
    (∀k<(image (thin v)).length,(image (thin v))[k]?=some (one (landing v y) k) ∧
      Output (landing v y) k k (one (landing v y) k)) ∧
    Ready (run (landing v y) (span (thin v))) y := by
  have q := returned a h
  refine ⟨?_,(Sieve.Ready.advance (v:=thin v) (n:=0) q a.opened.1).1⟩
  intro k l
  simpa only [Nat.zero_add] using Sieve.Ready.render (v:=thin v) (n:=0) q a.opened.1 l

end Rule30.MovingReel.Horn
