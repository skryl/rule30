import Rule30.CompassBellApertureSevenQuintChoice

/-!
A literal three-bit input, one fixed pair of exterior periods and a
selector chosen independently of all three bits.
-/
namespace Rule30.Watched.Control.Seven.Edge.Quint
open FeedRail

def size (N : Nat) := 6*(time N+45)
def raw (N : Nat) (g : Gate) (w : List Bool) :=
  initial N g (w[0]?.getD false) (w[1]?.getD false) (w[2]?.getD false)
def install (N : Nat) (g : Gate) := shell N (size N) (raw N g)

theorem tail (n d : Nat) (g : Gate) : Tail (delayRail (reader g) d n) (n+45) := by
  induction n generalizing d with
  | zero =>
    have a (cs : List Bool) : Tail (FeedRail.rewind cs terminal) (1+cs.length) := by
      induction cs with
      | nil => exact Tail.grow (r:=alternating) (n:=0) (fun _ => rfl) false
      | cons b cs ih => exact ih.grow b
    have u := a (pulses g)
    rw [show (pulses g).length=44 by simp [pulses]] at u
    exact u
  | succ n ih =>
    rw [delayRail,show n+1+45=n+45+1 by omega]
    exact (ih _).grow _

theorem exterior (N : Nat) (g : Gate) (a b z : Bool) (i : Int) (v : 15*N+22<i) :
    initial N g a b z i=wall 0 i := by
  rw [initial,paste,if_neg (by omega),flight,shift,patch,if_neg (by omega),
    if_neg (by omega),if_neg (by omega),if_neg (by omega),wall,wall,
    show (i-↑(15*N:Nat))%15=i%15 by omega]

theorem leftEnd (N : Nat) (g : Gate) (a b z : Bool) (j : Nat) :
    initial N g a b z (-↑(j+size N:Nat))=alternating j := by
  rw [initial,paste,if_pos (by omega),show (- -↑(j+size N:Nat):Int).toNat=j+size N by omega]
  exact tail (time N) 0 g j

theorem supported (N : Nat) (g : Gate) (a b z : Bool) :
    Anchor.Support (initial N g a b z) (size N) (N+2) := by
  constructor
  · unfold size;omega
  · intro i
    rw [shift,show (-↑i-↑(size N):Int)= -↑(i+size N:Nat) by omega]
    exact leftEnd N g a b z i
  intro i p;exact exterior N g a b z i (by omega)

theorem wired (N : Nat) (g : Gate) (w : List Bool) :
    (install N g).row w=raw N g w := by
  apply shell_eq
  · exact leftEnd N g _ _ _
  intro i l
  exact exterior N g _ _ _ i (by unfold literalB at l;omega)

theorem fixed (N : Nat) (g : Gate) (a b z : Bool) (i : Int)
    (f : i≠atA N) (l : i≠atB N) (v : i≠atZ N) :
    initial N g a b z i=initial N g false false false i := by
  unfold atA at f;unfold atB at l;unfold atZ at v
  simp only [initial,paste,flight,shift,patch,if_neg (show i-↑(15*N:Nat)≠5 by omega),
    if_neg (show i-↑(15*N:Nat)≠15 by omega),show i-↑(15*N:Nat)≠ -168 by omega,false_and,if_false]

variable {N : Nat}

theorem literal (u : 24≤N) (g : Gate) (a b z : Bool) :
    let s := (install N g).row [a,b,z]
    s (atA N)=a ∧ s (atB N)=b ∧ s (atZ N)=z ∧
    ∀ i : Int,i≠atA N → i≠atB N → i≠atZ N → s i=(install N g).row [false,false,false] i := by
  rw [wired,wired]
  change initial N g a b z (atA N)=a ∧ initial N g a b z (atB N)=b ∧
      initial N g a b z (atZ N)=z ∧ _
  refine ⟨?_,?_,?_,fixed N g a b z⟩
  · rw [initial,paste,if_neg (by unfold atA;omega),flight,shift,
      show atA N-↑(15*N:Nat)=5 by unfold atA;omega,patch,if_neg (by omega),if_pos rfl]
  · rw [initial,paste,if_neg (by unfold atB;omega),flight,shift,
      show atB N-↑(15*N:Nat)=15 by unfold atB;omega,patch,if_neg (by omega),
      if_neg (by decide),if_pos rfl]
  rw [initial,paste,if_neg (by unfold atZ;omega),flight,shift,
    show atZ N-↑(15*N:Nat)= -168 by unfold atZ;omega]
  cases z <;> rfl

theorem every (p : Bool → Bool → Bool) (q : Bool) :
    ∃ g : Gate,∀ N≥24,∀ a b z,
      let s := (install N g).row [a,b,z]
      Result s (if z then q else p a b) (time N+44) ∧
      run s 443 (site N)=signal a b z ∧
      (z=false → Result (intervene N s) q (time N-443+44)) := by
  obtain ⟨g,k,l⟩ := allMaps p q
  refine ⟨g,?_⟩
  intro N u a b z
  rw [wired]
  refine ⟨?_,control u g a b z,?_⟩
  · have v := ordinary u g a b z
    cases z <;> simp only [label,Bool.false_eq_true,if_false,if_true,k,l] at v ⊢ <;> exact v
  intro e;subst z
  rw [←k];exact revised u g a b

end Rule30.Watched.Control.Seven.Edge.Quint
