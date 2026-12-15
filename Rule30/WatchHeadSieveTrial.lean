import Rule30.WatchHeadSieveRejection

/-! On the original one-symbol copy experiment the first four-cell
flag on one is rejected. The receiver returns, tests another 369
rounds, then qualifies a later flag. On zero even the five-cell
signal occurs, but the longer word remains absent forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
open Watched.Control (build)

def tripTime (v : Bool) : Nat := if v then 24676 else 22176
def atTrip (v : Bool) := run (board v).x (tripTime v)

def Pattern (v : Bool) (x : Row) :=
  ∃ w, x=build (Watched.Control.ground 16) w ∧
    w%2^33=0x4aba3fa+2^32*(!v).toNat

theorem shape {u : Nat} {v : Bool} (a : valid u) (g : gate (nextWord u)=true)
    (q : upper (nextWord u) 16%128=1+64*(!v).toNat) :
    Pattern v (run (installed u) 36) := by
  obtain ⟨b,e⟩ := bypass a
  obtain ⟨p,s,k⟩ := result b g
  rw [show 36=20+16 by decide,run_add,e.eq,p]
  rw [←s,Nat.shiftRight_eq_div_pow] at q
  exact ⟨_,rfl,by omega⟩

theorem positive :
    (∃ u, valid u ∧ run (board true).x 17260=installed u) ∧
    First false (run (board true).x 17260) 7399 ∧
    Contact (board true).x 24676 ∧ Report (board true).x 24676 ∧ Pattern true (atTrip true) := by
  obtain ⟨u,a,k,h,_⟩ := through (Sentry.lawful true) checkOne
  rw [reset,Bool.and_eq_true,beq_iff_eq] at k
  obtain ⟨_,g,r⟩ := returns k.1
  obtain ⟨b,d⟩ := rearm a g r
  obtain ⟨w,c,p,l,j⟩ := through b k.2
  rw [high,beq_iff_eq] at p
  obtain ⟨f,t,z⟩ := passes p
  have mid : Span (board true).x 17260 (installed (afterTwo u/2^28)) := by
    rw [placed];exact h.trans d
  have late : Span (board true).x 24640 (installed w) := mid.trans l
  obtain ⟨rawHit,criterion⟩ := decideAt c t
  have sig : signalAt (run (board true).x 17260) 369 true := by
    rw [mid.eq];exact ⟨w,c,f,l.eq,j⟩
  have contact := late.contact rawHit
  refine ⟨⟨_,b,mid.eq⟩,sig.flag.2 rfl,contact,contact.report ?_,?_⟩
  · rw [run_add,late.eq]
    exact criterion.mpr z
  rw [atTrip,show tripTime true=24640+36 by rfl,run_add,late.eq]
  exact shape c t z

theorem negative :
    First false (board false).x 22159 ∧ Contact (board false).x 22176 ∧
    ¬guarded.eventually (board false).x ∧ Pattern false (atTrip false) := by
  obtain ⟨u,a,k,h,s⟩ := through (Sentry.lawful false) checkZero
  rw [low,Bool.and_eq_true,beq_iff_eq] at k
  obtain ⟨f,g,z⟩ := denied k.1
  have sig : signalAt (board false).x 1107 true := by
    rw [placed];exact ⟨u,a,f,h.eq,s⟩
  have d : Span (board false).x 22140 (installed u) := by rw [placed];exact h
  refine ⟨sig.flag.2 rfl,d.contact (n:=36) (decideAt a g).1,
    d.reject (rejected k.2 (by decide)),?_⟩
  rw [atTrip,show tripTime false=22140+36 by rfl,run_add,d.eq]
  exact shape a g z

theorem pattern (v : Bool) : Pattern v (atTrip v) := by
  cases v
  · exact negative.2.2.2
  exact positive.2.2.2.2

theorem shared (i : Int) (h : i<33) : atTrip false i=atTrip true i := by
  obtain ⟨x,a,p⟩ := pattern false
  obtain ⟨y,b,q⟩ := pattern true
  rw [a,b,build,build]
  split
  · rfl
  change x%2^33=0x4aba3fa+2^32*1 at p
  change y%2^33=0x4aba3fa+2^32*0 at q
  rw [Watched.initial _ 32 _ (by omega),show x%2^32=y%2^32 by omega,
    ←Watched.initial _ 32 _ (by omega)]

theorem different (v : Bool) : atTrip v 33=(!v) := by
  obtain ⟨x,a,p⟩ := pattern v
  rw [a,show (33:Int)=1+↑(32:Nat) by decide,Watched.Control.right,
    Watched.initial _ 33 _ (by decide),p]
  cases v <;> decide

theorem qualifiedCopy (v : Bool) :
    guarded.eventually (code.row [v]) ↔ Halts CTS.next target.marked (CTS.next (initial v)) := by
  rw [launchRow,mark]
  cases v
  · exact ⟨fun h => False.elim (negative.2.2.1 h),fun h => False.elim (Bool.false_ne_true h)⟩
  exact ⟨fun _ => rfl,fun _ => ⟨_,positive.2.2.2.1.1⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
