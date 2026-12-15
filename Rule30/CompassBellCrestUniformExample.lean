import Rule30.CompassBellCrestUniform

/-!
Unaligned unequal writes of lengths six and ten with two and
six ones respectively. On 10 the number of ones doubles forever.
On 01 the mark first occurs in the generated queue. This uses the
same table and installation for both input words.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform.Double
open Pulse (Word)
open Plan (Target)
open Aligned (frame Before First)
open Ribbon (trigger)

def short : Word := [true,false,true,false,false,false]
def long : Word := [true,true,true,true,true,true,false,false,false,false]

def target : Target where
  prog := ⟨4,by decide,fun i => if i.val=3 then [] else if i.val=1 then long else short⟩
  mark := ⟨3,by decide⟩
  width := 10
  expands := by decide
  fits := by decide

def scheme : Pattern target where
  stride := 2
  weight := 2
  lengths := by decide
  counts := by decide

def quiet : Word := [true,false]
def active : Word := [false,true]
def Good (z : Key target) := z.q.val%2=0 ∧ z.stop.val%2=0
def Group (u : List (Key target)) := ∀ z∈u, Good z

theorem unaligned : ¬Aligned.Fits target := by
  intro h
  have e := h ⟨0,by decide⟩ (by decide)
  revert e;decide

set_option maxHeartbeats 2000000 in
private theorem branch (z : Key target) (h : Good z) :
    (scheme.children z).length=2 ∧ Group (scheme.children z) := by
  rcases z with ⟨q,r,n,j⟩
  unfold Good at h
  unfold Group Good
  revert h
  revert q r n j
  decide +kernel

theorem growth (u : List (Key target)) (h : Group u) :
    (u.flatMap scheme.children).length=2*u.length ∧ Group (u.flatMap scheme.children) := by
  induction u with
  | nil => exact ⟨rfl,fun _ l => by contradiction⟩
  | cons z u ih =>
    have g := branch z (h z (.head _))
    have b := ih (fun y l => h y (.tail _ l))
    rw [List.flatMap_cons,List.length_append,g.1,b.1,List.length_cons,Nat.mul_succ]
    refine ⟨by omega,?_⟩
    intro y l
    rcases List.mem_append.mp l with e|e
    · exact g.2 y e
    exact b.2 y e

theorem safe (s : target.Frame) (h : Group (records target s)) : ¬target.reports s := by
  intro m
  obtain ⟨z,l,e⟩ := (reports target s).mp m
  have u := (h z l).1
  rw [e] at u
  revert u;decide

def current (d : Nat) := frame target (target.start quiet) d

theorem grows (d : Nat) :
    (records target (current d)).length=2^d ∧ Group (records target (current d)) := by
  induction d with
  | zero =>
    refine ⟨rfl,?_⟩
    change Group [⟨⟨0,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩⟩]
    intro z l
    rw [List.mem_singleton] at l
    subst z
    unfold Good;decide
  | succ d ih =>
    have g := growth _ ih.2
    rw [show current (d+1)=target.advance (current d) from Aligned.more ..,
      scheme.map _ (safe _ ih.2),Nat.pow_succ,Nat.mul_comm]
    rw [ih.1] at g
    exact g

theorem doubles (d : Nat) :
    (Plan.erase (current d).cells).count true=2^d ∧ ¬target.reports (current d) := by
  have g := grows d
  refine ⟨?_,safe _ g.2⟩
  have b := g.1
  simp only [records,labelLen,Aligned.roots,population] at b
  exact b

theorem silent :
    ¬trigger.eventually (scheme.deck.code.row quiet) ∧
    ¬Relay.alarm.eventually (scheme.deck.code.row quiet) := by
  have h : ¬Halts CTS.next target.marked (CTS.initial target.prog quiet) := by
    rw [←target.source_start,target.reach_iff]
    rintro ⟨d,m⟩
    exact (doubles d).2 m
  exact ⟨mt (scheme.exact quiet).1.mp h,mt (scheme.exact quiet).2.mp h⟩

private theorem atStart {p : Target} (a : Deck p) {w : Word} {d : Nat}
    (h : First p (p.start w) d) (u : (a.data w d).length=1) :
    Early.First (a.code.row w) 9 (11+286*Padded.offset p w d) ∧
    Queue.Flare.first (a.code.row w) (40+286*Padded.offset p w d) := by
  have b := (a.current w d h.1).mpr h.2
  obtain ⟨j,l,e⟩ := List.mem_iff_getElem.mp b
  have c : (a.data w d)[0]?=some true := by
    rw [show 0=j by omega,List.getElem?_eq_getElem l,e]
  obtain ⟨v,r⟩ := a.lead w (show d+1≤a.height from a.early w d h)
  have z : (a.requests w)[Padded.offset p w d]?=some true := by
    rw [Deck.requests,r,←a.counted,List.getElem?_append_left (by
      rw [a.counted,a.counted];exact Padded.ordered p w (by omega))]
    rw [Deck.lines,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,Deck.line,
       List.getElem?_append_left (by omega)]
    exact c
  obtain ⟨i,f,_⟩ := a.bound h
  have y := ((Aligned.discrepancy (a.requests w) w i).mp f).le z
  have q := a.live h.1 i f
  rw [show Padded.offset p w d=i by omega]
  exact Scope.fired f

theorem marked : First target (target.start active) 1 := by
  refine ⟨?_,?_⟩
  · intro i l
    rw [show i=0 by omega]
    unfold Target.reports;decide
  unfold Target.reports;decide

theorem generated :
    Early.First (scheme.deck.code.row active) 9 583 ∧
    Queue.Flare.first (scheme.deck.code.row active) 612 := by
  have a : (scheme.deck.data active 1).length=1 :=
    (scheme.count active 1).trans (by decide)
  have g := atStart scheme.deck marked a
  rw [show Padded.offset target active 1=2 by decide] at g
  exact g

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform.Double
