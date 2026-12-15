import Rule30.CompassBellApertureSevenCircuitTable

namespace Rule30.Watched.Control.Seven.Edge.Duet.Loop
open FeedRail

theorem inspection (n : Nat) (k : Slot) (a b : Bool) :
    let t := entry k a b
    Prefix (run (flight (n+1) a b) (time n+delay k.val)) t.span t.word := by
  let t := entry k a b
  let p := n+(8-advance a-t.margin)
  obtain ⟨_,l,r,s,u,_⟩ := bounds k a b
  have h := transit (ready a b) (departure a b) p t.margin
  rw [launch,←shifts,←Nat.left_distrib,
    show advance a+(p+t.margin)=n+1+7 by unfold p t;omega] at h
  have e : time n+delay k.val=7*rounds a b+70*p+t.ticks := by
    unfold time p t
    rw [Nat.left_distrib];omega
  have q : ∀ i<time n+delay k.val, ¬alarm.fires (run (flight (n+1) a b) i) := by
    intro i g
    apply (information (n+1) a b).1
    unfold time at *
    omega
  dsimp only
  rw [e] at q ⊢
  exact h.slice q (verified k a b).1

theorem naturalLeft {s : Row} {d : Nat} (h : Stable s)
    (q : ∀ i<d,¬alarm.fires (run s i)) :
    ∀ j : Int,j≤0 → run s d j=wall d j := by
  induction d with
  | zero => exact h
  | succ d ih => exact restores ⟨ih (fun i l => q i (by omega)),q d (by omega)⟩

theorem passage {s : Row} {d m k x : Nat}
    (h : Prefix s (m+k) x) (l : ∀ i : Int,i≤0 → s i=wall d i)
    (q : Motion.legal (portion d k) x=true) :
    Prefix (run s k) m (Motion.result (portion d k) x) := by
  induction k generalizing s x d with
  | zero => exact h
  | succ k ih =>
    rw [portion,Motion.legal,Motion.Op.ok,Motion.Op.update,Bool.and_eq_true] at q
    have a : Live d s := by
      refine ⟨l,?_⟩
      have r : s 0=clock d := by
        rw [l 0 (by decide),←left d 0 (by decide : (0:Int)≤0),center]
      have g : s 1=x.testBit 0 := h 0 (by omega)
      rw [Watched.alarm_iff,r,g]
      rintro ⟨u,v⟩
      have b := q.1
      rw [u,v] at b
      contradiction
    rw [Nat.add_comm k 1,run_add,Nat.add_comm 1 k]
    exact ih (h.tick a) (restores a) q.2

def change (s : Row) (i : Int) (f : Bool) := if f then flip s i else s

def contact (r k : Nat) : Int := 15*r+1+↑(offset k)

theorem toggled {s : Row} {k : Slot} {a b : Bool} (f : Bool)
    (h : Prefix s (entry k a b).span (entry k a b).word) :
    Prefix (change s (contact 0 k.val) f) (entry k a b).span (edited k a b f) := by
  intro i u
  cases f
  · exact h i u
  simp only [change,flip,if_true,edited,contact,Nat.testBit_xor,Nat.testBit_two_pow,h i u]
  by_cases p : i=offset k.val
  · subst i;simp
  simp [p,Ne.symm p]
  omega

theorem action {s : Row} {k : Slot} {a b : Bool}
    (h : Prefix s (entry k a b).span (entry k a b).word)
    (l : ∀ i : Int,i≤0 → s i=wall (726+delay k.val) i) (f : Bool) :
    run (change s (contact 0 k.val) f) (duration k) (contact 0 (k.val+1))=
      (output a b (k.val+1) ^^ f) := by
  let y := change s (contact 0 k.val) f
  let j := offset (k.val+1)
  let t := entry k a b
  let m := j+1+duration k+t.span
  let x := capture y m
  have eq : x%2^t.span=edited k a b f%2^t.span := by
    apply Match.clip
    intro i g
    rw [show x=capture y m by rfl,captured _ _ _ (by unfold m;omega)]
    exact toggled f h i g
  obtain ⟨p,q⟩ := Motion.sound (x:=x)
    (p:=⟨t.span,[(edited k a b f)%2^t.span]⟩)
    (List.mem_singleton.mpr eq) ((verified k a b).2.2 f)
  have u : Prefix y (j+1+duration k) x :=
    fun i g => (captured y m i (by unfold m;omega)).symm
  have v : ∀ i : Int,i≤0 → y i=wall (726+delay k.val) i := by
    intro i g
    have b : i≠contact 0 k.val := by unfold contact;omega
    cases f <;> simp [y,change,flip,b,l i g]
  have z := passage u v p j (by omega)
  exact z.trans ((Watched.initial _ (j+1) j (by omega)).trans (beq_iff_eq.mp q))

end Rule30.Watched.Control.Seven.Edge.Duet.Loop
