import Rule30.CouplerDualBand

/-! The eleven-symbol word recovers the full gate condition. Conversely
every ordinary waiting strobe produces exactly this word. -/
namespace Rule30.Coupler.Wicket.Dual
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x : Row} {a : Int} {t n m k : Nat}

theorem armed (f : Base x a 2) (h : Shows x a n) (l : 11≤n) : Ready (run x 11) a := by
  have init : ∀w : Fin 256,(states false 0).testBit w.val=true := by decide +kernel
  have g := narrow f h l (by decide) (init ⟨word x a 8,short ..⟩)
  have j : ∀w : Fin 256,(states false 11).testBit w.val=true →
      (w.val%16=6 ∨ w.val%16=10 ∨ w.val%16=14) ∧
      ((mask 0).testBit w.val≠true ↔ w.val.testBit 3=false) ∧
      ((mask 0).testBit w.val≠true → w.val%64=54) := by decide +kernel
  obtain ⟨p,q,r⟩ := j ⟨word (run x 11) a 8,short ..⟩ g.2
  dsimp only at p q r
  have e : Gate (run x 11) a := by
    rw [show (16:Nat)=2^4 from rfl,Port.shrink _ _ _ _ (by decide)] at p
    exact ⟨g.1.phase (by decide),p⟩
  rw [ne_eq,start e,Classical.not_not,word_bit _ _ (show 3<8 by decide)] at q
  rw [ne_eq,start e,Classical.not_not,show (64:Nat)=2^6 from rfl,Port.shrink _ _ _ _ (by decide)] at r
  exact ⟨e,q,r⟩

set_option maxHeartbeats 3500000 in
private theorem exactTest : ∀t : Fin 11,∀w : Fin 256,
    (mask t.val).testBit w.val=true →
    letter (w.val.testBit 0) (w.val.testBit 1)=target t.val := by decide +kernel

theorem display (g : Ready x a) (w : ¬Low x a 0) (l : t<11) :
    trace x a t=target t := by
  have d := (hold g.1 (fun u => w (g.2.1.mp u)) (t:=t) (by omega)).2
  have u := exactTest ⟨t,l⟩ ⟨word (run x t) a 8,short ..⟩ d
  dsimp only at u
  rw [word_bit _ _ (show 0<8 by decide),word_bit _ _ (show 1<8 by decide),
    Int.natCast_zero,Int.add_zero] at u
  exact u

theorem hop (k t : Nat) : target (11*k+t)=target t := by
  rw [target,target,show (11*k+t)%11=t%11 by omega]

theorem traceAdd (x : Row) (a : Int) (t n : Nat) :
    trace x a (t+n)=trace (run x t) a n := by rw [trace,trace,run_add]

theorem written (h : Compact.Survives x a k) : Shows x a (11*k) := by
  intro i l
  have d := before h.1 (k:=i/11) (fun j r => h.2 j (by omega))
  have f := display d (fun v => h.2 (i/11) (by omega) v) (t:=i%11) (by omega)
  rw [show i=11*(i/11)+i%11 by omega,traceAdd,hop]
  exact f

theorem read (g : Base x a 2) (h : Shows x a n) (e : 11*(k+1)≤n) :
    Compact.Survives (run x 11) a k := by
  have b := armed g h (by omega)
  refine ⟨b,?_⟩
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro l v
    have u := before b (k:=j) (fun i z => ih i z (by omega))
    have r := u.2.2 (u.2.1.mpr v)
    exact excludes u.1.1 (n:=6) (fun i z => by
      rw [←traceAdd,←traceAdd,show 11+(11*j+i)=11*(j+1)+i by omega,h _ (by omega),hop])
      (by decide) r

end Rule30.Coupler.Wicket.Dual
