import Rule30.DoubleRelayBobbinTrackPostBreakMark
import Rule30.WatchHeadCanalFerryShield

/-! Once eleven ticks have elapsed after a breach, all
future material at and east of the triggering site can be replaced.
Here we allow one complete ordinary eleven-tick step for simplicity. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Breach
open Cable.Ferry (Held)
open Cable.Ferry.Channel (Stream width edge)
set_option Elab.async false

def West (y : Nat → Row) (a : Int) :=
  ∀t,∀i<a,y (t+1) i=Rule30.step (y t) i

variable {y : Nat → Row} {m a i : Int} {s : Nat}

theorem West.move (w : West y a) (t : Nat) :
    West (fun j => y (t+j)) a := fun j u l => w (t+j) u l

private theorem width_bound : ∀v : Fin 11,v.val+1+Cable.Ferry.Channel.width (v.val+1)≤24 := by decide +kernel

theorem West.travels (w : West y a) (l : m+2≤a) (h : Held (y s) m) (k : Nat) :
    Held (y (s+11*k)) (m-3*↑k) := by
  have g : Stream (fun j => y (s+j)) m k := by
    intro i _ v u b e
    have z := width_bound ⟨v,u⟩
    change v+1+Cable.Ferry.Channel.width (v+1)≤24 at z
    apply w (s+(11*i+v))
    unfold edge at e;omega
  exact (g.held h).1

theorem West.western (w : West y a) (s : Nat) {n : Nat} (l : i≤a)
    (e : ∀j,j≤n → ¬gap (y (s+j)) i) :
    y s (i-1-↑n)=y s (i-1-↑n-120) := by
  induction n generalizing i with
  | zero =>
    simpa only [Int.natCast_zero,Int.sub_zero,show i-1-120=i-121 by omega] using
      (Classical.byContradiction (fun z => e 0 (by omega) (Or.inr z)) :
        y s (i-1)=y s (i-121))
  | succ n ih =>
    rw [show i-1-↑(n+1:Nat)=i-1-1-↑n by omega]
    apply ih (by omega)
    intro j u
    have p := not_or.mp (e j (by omega))
    have q := not_or.mp (e (j+1) (by omega))
    have one := Classical.byContradiction p.1
    have two := Classical.byContradiction p.2
    have three := Classical.byContradiction q.2
    rw [←Nat.add_assoc,w _ _ (by omega),w _ _ (by omega),Rule30.step,Rule30.step,
      show i-1+1=i by omega,show i-121+1=i-120 by omega,one,two,
      localRule,localRule,Bool.xor_left_inj] at three
    exact fun c => c.elim
      (fun z => z (by rw [show i-1-120=i-121 by omega];exact two))
      (fun z => z (by rw [show i-1-121=i-121-1 by omega];exact three))

theorem West.breaks (w : West y a) (h : Held (y s) m) (l : i≤a) (b : m≤i) :
    ∃j,j≤(i-m).toNat ∧ gap (y (s+j)) i := by
  apply Classical.byContradiction
  intro z
  have u := w.western s (n:=(i-m).toNat) l (fun j e g => z ⟨j,e,g⟩)
  obtain ⟨f,t⟩ := (arrive ..).mp h
  rw [show i-1-↑(i-m).toNat=m-1 by omega,t,f _ (by omega),stock,
    show (m-2-(m-1-120))%120=119 by omega] at u
  exact Bool.false_ne_true (u.trans (by decide +kernel))

theorem West.recurrent (w : West y a) (u : m+2≤a) (h : Held (y s) m)
    (l : i≤a) : frequent (fun t => gap (y t) i) := by
  intro M
  let k := (m-i).toNat+M
  obtain ⟨j,_,e⟩ := w.breaks (w.travels u h k) l (by unfold k;omega)
  exact ⟨_,by unfold k;omega,e⟩

theorem West.literal (w : West y a) (u : m+2≤a) (h : Held (y s) m)
    (k : Nat) (b : m=i+3*↑k) : (mark i).fires (y (s+11*k)) := by
  have g := w.travels u h k
  rw [show m-3*↑k=i by omega] at g
  exact on_wall g

end Rule30.DoubleRelay.Bobbin.Track.Post.Breach
