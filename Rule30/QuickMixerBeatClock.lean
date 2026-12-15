import Rule30.QuickMixerBeat

/-! At one fixed site the extra high is present exactly one tick
after each physical five-site alarm. No phase input goes to the detector. -/
namespace Rule30.Quick.Seven.Mixer.Beat
open Lifetime (Box InBox)
open Sampler (front rear rest)
open Decade (Rail packed)
set_option maxRecDepth 6000

def trace (z : Row) (t : Nat) := run z t 1

def Changed (z : Row) (t : Nat) :=
  ∃k,t=102+108*k ∧ Heard z k

def Exact (z : Row) := ∀t, trace z t≠beat t ↔ Changed z t

variable {r : Nat → Rail} (h : Wired watch r) {x : Nat}
  (g : InBox x (rear false 0))

include g in
theorem beginning (p : Rail) {d : Nat} (l : d<30) :
    trace (setUp p x) d=beat d := by
  change run (Decade.start p rest 30 x) d 1=_
  rw [(prep g).1.run _ _ (by omega)]
  exact (tail g l).trans ((show ∀i : Fin 30, rearBits.testBit i.val=beat i.val
    by decide +kernel) ⟨d,l⟩)

include h g in
theorem listen (k d : Nat) (l : d<54) :
    trace (setUp (r 0) x) (30+108*k+d)=beat (30+108*k+d) := by
  obtain ⟨⟨v,a⟩,e⟩ := reach h g k
  rw [trace,run_add,e,h (2*k),even]
  change run (Decade.start (r (2*k+1)) Op.sample.schedule 54 _) d 1=_
  rw [(sample a).legal.run _ _ (by omega)]
  exact (sampling a l).trans (by unfold beat;rw [show (30+108*k+d)%108=(30+d)%108 by omega])

private theorem out : ∀v,∀d : Fin 54,
    (emitTrace v).1.testBit d.val≠beat (84+d.val) ↔ d.val=18 ∧ v=false := by
  decide +kernel

include h g in
theorem broadcast (k d : Nat) (l : d<54) :
    trace (setUp (r 0) x) (84+108*k+d)≠beat (84+108*k+d) ↔
      d=18 ∧ Heard (setUp (r 0) x) k := by
  obtain ⟨⟨v,a⟩,e⟩ := reach h g k
  let y := state (Sampler.resume x) k
  have q := sample a
  have m := emit q.next
  have p : run (setUp (r 0) x) (84+108*k)=packed (r (2*k+1)) (carry .sample y) := by
    rw [show 84+108*k=30+108*k+54 by omega,run_add,e,h (2*k),even]
    exact q.legal.final _
  have b : flag (setUp (r 0) x) (k+1)=(!(answer .sample v y)) := by
    rw [flag,show 30+108*(k+1)=84+108*k+54 by omega,run_add,p,h (2*k+1),odd]
    change run (Decade.start (r (2*k+1+1)) Op.emit.schedule 54 _) 54 7=_
    rw [m.legal.final]
    exact (stored m.next).1

  rw [trace,run_add,p,h (2*k+1),odd,←(execute h g).heard,b,Bool.not_eq_true']
  change run (Decade.start (r (2*k+1+1)) Op.emit.schedule 54 _) d 1≠_ ↔ _
  rw [m.legal.run _ _ (by omega),show beat (84+108*k+d)=beat (84+d) by
    unfold beat;rw [show (84+108*k+d)%108=(84+d)%108 by omega]]
  change (Decade.word _ Op.emit.schedule d).testBit 0≠_ ↔ _
  rw [(emit_columns q.next l).1]
  exact out _ ⟨d,l⟩

include h g in
theorem exactClock : Exact (setUp (r 0) x) := by
  intro t
  by_cases a : t<30
  · rw [beginning g _ a]
    unfold Changed
    exact iff_of_false (by simp) (by rintro ⟨k,e,_⟩;omega)
  let k := (t-30)/108
  have u : 30+108*k≤t ∧ t<138+108*k := by unfold k;omega
  by_cases b : t<84+108*k
  · have c := listen h g k (t-(30+108*k)) (by omega)
    rw [show 30+108*k+(t-(30+108*k))=t by omega] at c
    rw [c]
    exact iff_of_false (by simp) (by rintro ⟨j,e,_⟩;omega)
  have c := broadcast h g k (t-(84+108*k)) (by omega)
  rw [show 84+108*k+(t-(84+108*k))=t by omega] at c
  rw [c]

  constructor
  · rintro ⟨d,m⟩
    exact ⟨k,by omega,m⟩
  rintro ⟨j,e,m⟩
  have : j=k := by omega
  subst j
  exact ⟨by omega,m⟩

end Rule30.Quick.Seven.Mixer.Beat
