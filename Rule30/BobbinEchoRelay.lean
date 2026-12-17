import Rule30.BobbinEchoSource

/-! Each high can be perturbed at any tick through its own read. Its change also trips the fixed alarm. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Echo
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (alarm reports pin due point physical)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {w : Word} {i j k m n p r s t d : Nat}

theorem erased (n : Nat) (k : Fin 6) (h : offset k=0) (l : t≤date k) :
    ∀ i w,¬Crossing.parse (delay n) true true (ordinal k)
      (trial (delay n) (lag k) t (date k)) i (true::w) := by
  have g := pending k
  rw [h] at g
  obtain ⟨v,q⟩ : ∃ v,Pin.tape (ordinal k)=true::v := by
    cases f : Pin.tape (ordinal k) with
    | nil => rw [f] at g;cases g
    | cons b v =>
      rw [f] at g
      simp at g
      exact ⟨v,by rw [g]⟩
  have e := Pin.date _ _ (Pin.forever (ordinal k))
  unfold Pin.tape at q
  rw [q] at e
  intro i w
  unfold Crossing.parse
  apply Queue.Binary.noHead (c:=carrier (delay n)) (n:=Pin.elapsed true true (ordinal k))
    (j:=ordinal k) (v:=v) (head:=true) e
  have u := (symbols k).2.1
  rw [h,Nat.add_zero] at u
  have z : Pin.time true true (ordinal k)=date k := timestamp _
  have p := ray (delay n) (lag k) l
  rw [←u,taps,z,carrier,←Crossing.seen,Crossing.moving,Crossing.now,z]
  exact ⟨p.1,fun _ f => p.2 _ (by unfold site point;omega)⟩

theorem relay (n : Nat) (k : Fin 3) (l : t≤date (heard k)) :
    let u := heard k
    let z := trial (delay n) (lag (born k)) t
    z (date u) (loc n u)≠actual (delay n) (date u) (loc n u) ∧
    (∀ i w,¬Crossing.parse (delay n) true true (ordinal u) (z (date u)) i (true::w)) ∧
    reports z (due (delay n)+lag u) := by
  have h : lag (born k)=lag (heard k) ∧ offset (heard k)=0 ∧ openPhase (lag (heard k)) := by
    clear l;unfold openPhase;decide +revert +kernel
  dsimp only
  rw [h.1]
  refine ⟨(ray _ _ l).1,erased n _ h.2.1 l,first _ h.2.2 ?_⟩
  have := (symbols (heard k)).2.2.2
  rw [limit]
  omega

theorem link (n : Nat) (j k : Fin 6) (l : j.val<k.val) :
    (altered n j (date k) (loc n k)≠actual (delay n) (date k) (loc n k) ↔
      j.val≠1 ∨ k.val≠2) := by
  by_cases u : j.val<4
  · rw [changes n j k u l,affected]
    by_cases g : j.val≠1 ∨ k.val≠2
    · rw [decide_eq_true g,Bool.xor_true]
      exact iff_of_true (by simp) g
    rw [decide_eq_false g,Bool.xor_false]
    exact iff_of_false (by simp) g
  have v : lag j=lag k := by
    have v : ∀ i m : Fin 6,i.val<m.val → ¬i.val<4 → lag i=lag m := by decide +kernel
    exact v _ _ l u
  rw [altered,v]
  exact iff_of_true (ray _ _ (Nat.le_of_lt (sorted j k l))).1 (by omega)

end Rule30.ForwardLoom.Bobbin.Fifo.Echo
