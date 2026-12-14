import Rule30.Cook
import Rule30.Ruler

/-!
Fixed words in a row and fixed temporal words cannot distinguish phases
of a recurrent moving orbit. The same word returns arbitrarily late,
displaced to the right by its waiting time. The period may depend on how
far to the left that particular occurrence reaches.
-/
namespace Rule30.Cook
open Ruler (frame)

/-- Recurrence of every suffix in the frame moving right at unit speed. -/
def Returns (x : Row) (s : Nat) : Prop :=
  ∀ l : Int, ∃ p : Nat, 0<p ∧ ∀ t≥s, ∀ i≥l, frame x (t+p) i=frame x t i

theorem ofTail (x : Row) (offset : Int) (s p : Nat) (positive : 0<p)
    (h : ∀ j>offset, frame x (s+p) j=frame x s j) : Returns x s := by
  have top : ∀ j<0, Cascade.frame x offset (s+p) j=Cascade.frame x offset s j := by
    intro j hj
    have e := h (offset-j) (by omega)
    unfold frame at e
    unfold Cascade.frame
    rwa [show offset+↑(s+p:Nat)-j=offset-j+↑(s+p:Nat) by omega,
      show offset+↑s-j=offset-j+↑s by omega]
  intro l
  let n := (offset-l+1).toNat
  refine ⟨p*2^n,Nat.mul_pos positive (Nat.two_pow_pos n),?_⟩
  intro t ht i hi
  have e := Cascade.repeat_from_tail x offset s p top n (t-s) (offset-i)
    (by unfold n;omega)
  rw [Nat.add_sub_of_le ht] at e
  unfold Cascade.frame at e
  rwa [show offset+↑(t+p*2^n:Nat)-(offset-i)=i+↑(t+p*2^n:Nat) by omega,
    show offset+↑t-(offset-i)=i+↑t by omega] at e

theorem periodic (x : Row) (offset : Int) (q : Nat) (positive : 0<q)
    (h : ∀ i>offset, x (i+q)=x i) : ∃ s, s<2^q ∧ Returns x s := by
  obtain ⟨s,p,u,b,g⟩ := Cascade.periodic_tail_repeat x offset q positive h
  refine ⟨s,by omega,ofTail x offset s p u ?_⟩
  intro i hi
  have w := g (offset-i) (by omega)
  unfold Cascade.frame at w
  rwa [show offset+↑(s+p:Nat)-(offset-i)=i+↑(s+p:Nat) by omega,
    show offset+↑s-(offset-i)=i+↑s by omega] at w

theorem blank (x : Row) (offset : Int) (h : ∀ i>offset, x i=false) : Returns x 0 := by
  refine ofTail x offset 0 1 (by decide) ?_
  intro i hi
  change step x (i+1)=x (i+0)
  rw [step,h _ (by omega),h _ (by omega),h _ (by omega),h _ (by omega)]
  rfl

namespace Marker
variable (m : Marker)

theorem translate (x : Row) (a t : Nat) (i : Int) :
    m.present (frame x a) t i ↔ m.present x (a+t) (i+a) := by
  unfold present observes
  apply forall_congr'
  intro k
  let r := i+↑(m.dx k)-↑(t+m.dt k:Nat)
  have e := congrFun (Ruler.add x a (t+m.dt k)) r
  change run x (a+(t+m.dt k)) (r+↑(a+(t+m.dt k):Nat)) =
    run (frame x a) (t+m.dt k) (r+↑(t+m.dt k:Nat)) at e
  rw [show r+↑(a+(t+m.dt k):Nat)=i+↑a+↑(m.dx k) by unfold r;omega,
    show r+↑(t+m.dt k:Nat)=i+↑(m.dx k) by unfold r;omega,←Nat.add_assoc] at e
  exact iff_of_eq (congrArg (fun b => b=m.word.get k) e.symm)

/-- Once the tail cycles, every occurrence travels arbitrarily far.
This concerns replicas of the finite word, not the motion of one object. -/
theorem again {x : Row} {s t : Nat} {i : Int} (r : Returns x s)
    (a : s≤t) (h : m.present x t i) :
    ∃ p : Nat, 0<p ∧ ∀ n : Nat, m.present x (t+p*n) (i+↑(p*n:Nat)) := by
  obtain ⟨p,hp,g⟩ := r (i-t-m.word.length)
  refine ⟨p,hp,?_⟩
  intro n
  induction n with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero,Int.ofNat_zero,Int.add_zero] using h
  | succ n ih =>
    intro k
    have b := m.short k
    let j := i+↑(m.dx k)-↑(t+m.dt k:Nat)
    have w := g (t+p*n+m.dt k) (by omega) j (by unfold j;omega)
    unfold frame at w
    rw [show j+↑(t+p*n+m.dt k+p:Nat)=i+↑(p*(n+1):Nat)+↑(m.dx k) by
          unfold j;rw [Nat.mul_succ];omega,
        show j+↑(t+p*n+m.dt k:Nat)=i+↑(p*n:Nat)+↑(m.dx k) by unfold j;omega,
        show t+p*n+m.dt k+p=t+p*(n+1)+m.dt k by rw [Nat.mul_succ];omega] at w
    exact w.trans (ih k)

theorem after (x : Row) (a : Nat) :
    m.eventually (frame x a) ↔ ∃ t i, a≤t ∧ m.present x t i := by
  constructor
  · rintro ⟨t,i,h⟩
    exact ⟨_,_,Nat.le_add_right a t,(m.translate ..).mp h⟩
  rintro ⟨t,i,g,h⟩
  refine ⟨t-a,i-↑a,(m.translate ..).mpr ?_⟩
  rwa [Nat.add_sub_of_le g,Int.sub_add_cancel]

theorem forward {x : Row} {s a : Nat} (r : Returns x s) (ha : s≤a)
    (b : Nat) (e : m.eventually (frame x a)) : m.eventually (frame x b) := by
  obtain ⟨t,i,h,z⟩ := (m.after ..).mp e
  obtain ⟨p,hp,f⟩ := m.again r (Nat.le_trans ha h) z
  have u : b≤p*b := by simpa using Nat.mul_le_mul_right b hp
  exact (m.after ..).mpr ⟨_,_,Nat.le_trans u (Nat.le_add_left _ _),f b⟩

theorem phases {x : Row} {s a b : Nat} (r : Returns x s) (ha : s≤a) (hb : s≤b) :
    m.eventually (frame x a) ↔ m.eventually (frame x b) :=
  ⟨m.forward r ha b,m.forward r hb a⟩

end Marker
end Rule30.Cook
