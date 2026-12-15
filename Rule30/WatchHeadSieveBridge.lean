import Rule30.WatchHeadSieveSafe

/-! Every ordinary twenty-tick Sentry round fits in the lower receiver.
Even when the upper four-site flag fires, the lower receiver waits
for at least the next round. A second miss can restore both. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
open Watched.Control (clock build)

def below (y : Nat) := 2+4*y

theorem linked (y : Nat) : station (below y)=installed y := by
  rw [station,same,show seed (below y)=pack y by
    change 0x2bf1de4+2^26*(2+4*y)=0xabf1de4+2^28*y
    omega]

theorem lawful {y : Nat} (h : valid y) : allowed (below y) := by
  have s : ∀ i : Fin 16, valid i.val → allowed (below i.val) := by unfold allowed;decide +kernel
  have q : valid (y%16) := by rwa [valid,Nat.mod_mod]
  have a := s ⟨y%16,by omega⟩ q
  change allowed (below (y%16)) at a
  rw [allowed,below,show (2+4*(y%16))%32=(2+4*y)%32 by omega] at a
  exact a

theorem before {y : Nat} (h : valid y) : gate (below y)=false := by
  rw [←sample (lawful h),linked]
  obtain ⟨a,e⟩ := Sentry.stage h 15 (by decide)
  rw [accepts,if_neg (by decide)] at a
  rw [e,show (27:Int)=1+↑(26:Nat) by decide,Watched.Control.right,
      Watched.initial _ 28 26 (by decide),a.1]
  cases active y <;> decide

structure Span (x : Row) (n : Nat) (y : Row) : Prop where
  eq : run x n=y
  silent : ∀ j<n, ¬raw.fires (run x j)

def Contact (x : Row) (t : Nat) :=
  raw.fires (run x t) ∧ ∀ j<t, ¬raw.fires (run x j)

def Report (x : Row) (t : Nat) :=
  guarded.fires (run x t) ∧ ∀ j<t, ¬guarded.fires (run x j)

variable {x y z : Row} {m n : Nat}

theorem Span.trans (a : Span x m y) (b : Span y n z) : Span x (m+n) z := by
  constructor
  · rw [run_add,a.eq,b.eq]
  intro t l
  by_cases p : t<m
  · exact a.silent _ p
  rw [show t=m+(t-m) by omega,run_add,a.eq]
  exact b.silent _ (by omega)

theorem Span.contact (a : Span x m y) (b : Contact y n) : Contact x (m+n) :=
  ⟨by rw [run_add,a.eq];exact b.1,(a.trans (show Span y n (run y n) from ⟨rfl,b.2⟩)).silent⟩

theorem Contact.report (a : Contact x n) (h : guarded.fires (run x n)) : Report x n :=
  ⟨h,fun _ l g => a.2 _ l (refines g)⟩

theorem Span.reject (a : Span x m y) (b : ¬guarded.eventually y) : ¬guarded.eventually x := by
  rintro ⟨t,g⟩
  by_cases p : t<m
  · exact a.silent _ p (refines g)
  exact b ⟨t-m,by rw [←a.eq,←run_add,Nat.add_sub_of_le (by omega)];exact g⟩

def nextWord (u : Nat) := update (below u)
def afterTwo (u : Nat) := seed (update (nextWord u))

theorem bypass {u : Nat} (a : valid u) :
    allowed (nextWord u) ∧ Span (installed u) 20 (station (nextWord u)) := by
  obtain ⟨b,e,d⟩ := renew (lawful a) (before a)
  rw [linked] at e d
  exact ⟨b,e,d⟩

theorem rearm {u : Nat} (a : valid u) (g : gate (nextWord u)=false) (r : ready (afterTwo u)) :
    valid (afterTwo u/2^28) ∧ Span (installed u) 40 (installed (afterTwo u/2^28)) := by
  obtain ⟨v,e⟩ := bypass a
  obtain ⟨_,j,k⟩ := renew v g
  have p : station (update (nextWord u))=installed (afterTwo u/2^28) := by
    rw [same,pack,←r.1,Nat.mod_add_div];rfl
  exact ⟨r.2,e.trans (n:=20) ⟨j.trans p,k⟩⟩

theorem decideAt {u : Nat} (a : valid u) (g : gate (nextWord u)=true) :
    Contact (installed u) 36 ∧
    (guarded.fires (run (installed u) 36) ↔ upper (nextWord u) 16%128=1) := by
  obtain ⟨v,e⟩ := bypass a
  refine ⟨e.contact (n:=16) (hit v g),?_⟩
  rw [show 36=20+16 by decide,run_add,e.eq,qualified v,and_iff_right g]

theorem through {u n : Nat} {ok : Nat → Bool} (a : valid u) (h : inspect n ok u=true) :
    ∃ v, valid v ∧ ok v=true ∧ Span (installed u) (20*n) (installed v) ∧
      Silence false (installed u) (20*n) := by
  induction n generalizing u with
  | zero => exact ⟨u,a,h,⟨rfl,fun _ l => by omega⟩,fun _ l => by omega,fun _ l => by omega⟩
  | succ n ih =>
    rw [inspect,Bool.and_eq_true,Bool.not_eq_true',fast_eq] at h
    obtain ⟨b,e⟩ := runCycle a h.1
    obtain ⟨v,g,k,d,p,q⟩ := ih b h.2
    have s : Span (installed u) 20 (installed (cycle u)) := ⟨e,(bypass a).2.silent⟩
    rw [Nat.mul_succ,Nat.add_comm]
    refine ⟨v,g,k,s.trans d,?_,?_⟩
    · intro j l
      by_cases w : j<20
      · exact baseline a j w
      rw [show j=20+(j-20) by omega,run_add,e]
      exact p _ (by omega)
    intro j l
    by_cases w : j<20
    · exact missed a h.1 false _ w
    rw [show j=20+(j-20) by omega,run_add,e]
    exact q _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
