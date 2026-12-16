import Rule30.PentaTollSwiftWait
import Rule30.PentaTollSwiftBit

/-! An unedited single-bit test. The two inputs have the same
length, differ at exactly one arbitrarily distant site, and work for
every choice of their common periodic tail. The first admitted high
can be delayed beyond any prescribed time. -/
namespace Rule30.Penta.Toll.Swift.Idle
open EyeLatch (flip)
set_option Elab.async false
variable {p : Program} {x y : Row} {d n j : Nat}

theorem Near.receive (g : Near (length*n+8) x y) (l : j≤n) (p : Program) :
    Swift.receive p x j=Swift.receive p y j := by
  cases j with
  | zero => simp [Swift.receive,contacts]
  | succ j =>
    rw [Swift.receive,Swift.receive,timestamp _ _ (by omega),timestamp _ _ (by omega),
      g.later _ (by unfold length at *;omega)]

theorem boundary (f : Nat → Prop) (n : Nat) (a : ¬f 0) (b : f n) :
    ∃i,¬f i ∧ f (i+1) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases g : f n
    · exact ih g
    exact ⟨_,g,b⟩

theorem different {s : Int} (ne : seam x y s≠seam x y (s+1)) :
    seam x y s=flip (seam x y (s+1)) s := by
  have away (i : Int) (h : i≠s) : seam x y s i=seam x y (s+1) i := by
    by_cases b : i<s
    · rw [seam,seam,if_pos b,if_pos (by omega)]
    rw [seam,seam,if_neg b,if_neg (by omega)]
  have e : seam x y s s≠seam x y (s+1) s := by
    intro h
    apply ne
    funext i
    by_cases b : i=s
    · rwa [b]
    exact away i b
  funext i
  by_cases b : i=s
  · rw [b,EyeLatch.flip,if_pos rfl]
    exact (show ∀a b : Bool,a≠b → a=(!b) by decide) _ _ e
  rw [EyeLatch.flip,if_neg b,away i b]

theorem within {s : Int} (a : First p x n) (b : receive p (flip x s) n=false) :
    s≤↑(length*n:Nat)-124 := by
  have g := a.2
  have l : 0<n := by
    cases n with
    | zero => simp [receive,contacts] at g
    | succ => omega
  have f : run x (length*n-344) 220≠run (flip x s) (length*n-344) 220 := by
    intro h
    rw [receive,timestamp _ _ l,h,←timestamp _ _ l,←receive,b] at g
    contradiction
  obtain ⟨i,t,k⟩ := EyeLatch.follows f
  have z : i=s := by
    apply Decidable.byContradiction
    intro q
    exact t (by rw [EyeLatch.flip,if_neg q])
  have := EyeLatch.bounds k
  unfold length at *
  omega

theorem Silent.pulse (a : Silent p d) (w t : Nat) :
    ∃n,∃s : Int,∃x : Row,t<n ∧ 8+↑(length*t+w:Nat)≤s ∧ s≤↑(length*n:Nat)-124 ∧
      Fits x p ∧ Fits (flip x s) p ∧ First p x n ∧ ∀j,j≤n → receive p (flip x s) j=false := by
  obtain ⟨y,e,g,h⟩ := a
  let m := 8+(length*t+w)
  obtain ⟨l,v,_,_,b⟩ := h (length*t+w) t
  let east : Period := ⟨[false],by decide⟩
  let z := (input p d east).row v
  have o : Near m z y := (b east).1
  let f (i : Nat) := seam y z (↑m+↑i)
  have front (i : Nat) : Near m (f i) y := by
    intro j c
    unfold f
    rw [seam,if_pos (by omega)]
    exact o j c
  have start : f 0=y := by
    funext j
    unfold f
    rw [seam]
    split
    · exact o j (by omega)
    rfl
  have final : Near (length*l+8) (f (length*l+8)) z := by
    intro j c
    unfold f
    rw [seam,if_pos (by omega)]
  let wakesAt (i : Nat) := ∃j,j≤l ∧ receive p (f i) j=true
  obtain ⟨i,bad,j,u,q⟩ := boundary wakesAt (length*l+8) (by
    rintro ⟨k,_,r⟩
    rw [start,g] at r
    contradiction) ⟨l,Nat.le_refl _,(final.receive (Nat.le_refl _) p).trans (b east).2.2⟩
  obtain ⟨n,_,r,s⟩ := firstHigh (j:=0) j (Nat.zero_le _) q
  have bound : n≤l := by
    apply Nat.le_of_not_gt
    intro h
    rw [s _ (Nat.zero_le _) (by omega)] at q
    contradiction
  have wake : First p (f (i+1)) n := ⟨fun k h => s _ (Nat.zero_le _) h,r⟩
  have quiet (k : Nat) (a : k≤n) : receive p (f i) k=false :=
    Bool.eq_false_iff.mpr (fun l => bad ⟨k,by omega,l⟩)
  have near (k : Nat) : Near (length*t+8) (f k) y := fun j a => front k j (by unfold m;omega)
  have installed (k : Nat) : Fits (f k) p :=
    Near.ready (fun j l => near k j (by omega)) e
  have late : t<n := by
    apply Nat.lt_of_not_ge
    intro l
    rw [(near _).receive l p,g] at r
    contradiction
  have swap : f i=flip (f (i+1)) (↑m+↑i) := by
    have ne : f i≠f (i+1) := fun q => bad ⟨n,bound,by rw [q,r]⟩
    unfold f at *
    rw [show (↑m:Int)+↑(i+1:Nat)=↑m+↑i+1 by omega] at ne ⊢
    exact different ne
  have l := installed i
  rw [swap] at quiet l
  exact ⟨n,↑m+↑i,f (i+1),late,by unfold m;omega,within wake (quiet n (Nat.le_refl _)),
    installed _,l,wake,quiet⟩


def Pulses (p : Program) (d : Nat) :=
  ∀w t : Nat,∃n,∃s : Int,∃a b : List Bool,
    t<n ∧ 8+↑(length*t+w:Nat)≤s ∧ s≤↑(length*n:Nat)-124 ∧
    a.length=length*n ∧ b.length=length*n ∧
    ∀east,let x := (input p d east).row a
          let y := (input p d east).row b
          y=flip x s ∧ First p x n ∧ ∀j,j≤n → receive p y j=false

theorem Silent.pulses (a : Silent p d) (r : Repeats p d) : Pulses p d := by
  intro w t
  obtain ⟨n,s,x,l,g,b,e,f,h,q⟩ := a.pulse w t
  refine ⟨n,s,eastWord x (length*n),eastWord (flip x s) (length*n),
    l,g,b,eastLength _ _,eastLength _ _,?_⟩
  intro east
  have m := splice r e east (length*n)
  have u := splice r f east (length*n)
  refine ⟨?_,⟨fun j z => (m.receive (by omega) p).trans (h.1 j z),
    (m.receive (Nat.le_refl _) p).trans h.2⟩,fun j z => (u.receive z p).trans (q j z)⟩
  funext i
  by_cases small : i<↑(length*n+8)
  · rw [u _ small,EyeLatch.flip,EyeLatch.flip,m _ small]
  let k := (i-8).toNat
  have z : i=8+↑k := by unfold k;omega
  rw [EyeLatch.flip,if_neg (by omega),z,eastBit,eastBit,
    dif_neg (by rw [eastLength];unfold k;omega),dif_neg (by rw [eastLength];unfold k;omega),
    eastLength,eastLength]

end Rule30.Penta.Toll.Swift.Idle
