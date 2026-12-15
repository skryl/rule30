import Rule30.WatchHeadCanalDockTagResult

/-! A generated letter at the first empty slot. One common row
is translated by length. Only actual input letters get toggles. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Echo
open Fast (Clock)
open Ruler (frame)

def onset (l : Nat) := 1+2^(3*l)*38
def tick (l : Nat) := 2*onset l
def span (n : Nat) := 6+2*n
def atPin (l j : Nat) : Int := -↑(tick l+offset j:Nat)

theorem even (l : Nat) : tick l%2=0 := by unfold tick;omega

theorem grow {l m : Nat} (h : l≤m) : tick l≤tick m := by
  have := Nat.pow_le_pow_right (by decide : 0<2) (show 3*l≤3*m by omega)
  unfold tick onset
  omega

theorem normalized (s : Deck) {u v : Nat} (p : u≤v) :
    run (s.base v) (v-u)=s.base u := by
  apply Edge.unique (t:=u+s.gap) ((s.finite v).run _) (s.finite u)
  rw [←run_add,show v-u+(u+s.gap)=v+s.gap by omega,s.restored,s.restored]

theorem scaled (j : Nat) : tick (2*j+1)=2+2*2^(address j)*19 := by
  rw [tick,onset,address,show 3*(2*j+1)=6*j+3 by omega,
    show 6*j+4=6*j+3+1 by omega,Nat.pow_succ 2 (6*j+3)]
  omega

theorem higher {j l : Nat} (h : 2*j+1<l) :
    ∃ k, tick l=2+2*2^(address j)*(2*k) := by
  obtain ⟨i,hi⟩ : ∃ i, 3*l=6*j+4+i := ⟨3*l-(6*j+4),by omega⟩
  refine ⟨2^i*19,?_⟩
  rw [tick,onset,hi,Nat.pow_add,address,Nat.mul_add]
  simp only [Nat.mul_assoc,show ∀ a : Nat, 2*(a*19)=a*38 from by intro a;omega]

variable {s : Deck} {d j l m : Nat}

theorem returnAt (p : Slot s d j) (u : Nat) (e : u%2=0) :
    Rightmost (frame (s.base u) (2*2^j)) (s.base u) (-↑(u+d:Nat)) := by
  let f : Frame s u := ⟨s.base u,e,fun _ _ => rfl,fun _ _ => rfl⟩
  have h : Tune s u (s.base u) d false := ⟨by rw [Bool.xor_false],fun _ _ => rfl⟩
  rw [←h.position p (f.sender []) rfl rfl]
  exact (f.sender []).change _

private theorem twice {x : Row} {a : Int} {p : Nat} (r : Rightmost (frame x p) x a) (k : Nat) :
    ∀ i≥a, frame x (p*(2*k)) i=x i := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin];exact fun _ _ => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_add,Nat.mul_two,←Nat.add_assoc,Ruler.add,Ruler.add]
    intro i l
    have f : ∀ b≥a, frame (frame x (p*(2*k))) p b=frame x p b :=
      Ruler.same ih p
    rw [Ruler.same f _ _ l]
    have h := Ruler.front r p
    by_cases g : i=a
    · subst i
      rw [Bool.eq_not_of_ne h.1,Bool.eq_not_of_ne r.1,Bool.not_not]
    rw [h.2 _ (by omega),r.2 _ (by omega)]

theorem gap {x : Row} {a : Int} {p : Nat} (r : Rightmost (frame x p) x a)
    (k : Nat) : Rightmost (frame x (p*(2*k+1))) x a := by
  rw [Nat.mul_add,Nat.mul_one,Ruler.add]
  have h := Ruler.same (twice r k) p
  exact ⟨by rw [h _ (Int.le_refl _)];exact r.1,
    fun i l => (h _ (by omega)).trans (r.2 _ l)⟩

theorem original (p : Slot s (offset j) (address j)) (h : 2*j+1<l) (v : l≤m) :
    ∀ i≥atPin l j, s.base (tick m) (i+↑(tick l)-↑(tick m))=s.base (tick l) i := by
  obtain ⟨k,a⟩ := higher h
  obtain ⟨r,b⟩ := higher (j:=j) (by omega : 2*j+1<m)
  have t := grow v
  have e : tick m-tick l=2*2^(address j)*(2*(r-k)) := by
    rw [Nat.mul_sub, Nat.mul_sub]
    omega
  have g := twice (returnAt p (tick m) (even m)) (r-k)
  rw [←e] at g
  intro i q
  unfold atPin at q
  have u := g (i+↑(tick l)-↑(tick m)) (by omega)
  rw [frame,normalized s t,show i+↑(tick l)-↑(tick m)+↑(tick m-tick l:Nat)=i by omega] at u
  exact u.symm

theorem generated (p : Slot s (offset j) (address j)) (v : 2*j+1<m) :
    Rightmost (fun i => s.base (tick m) (i+↑(tick (2*j+1))-↑(tick m)))
      (s.base (tick (2*j+1))) (atPin (2*j+1) j) := by
  obtain ⟨r,b⟩ := higher v
  have t := grow (Nat.le_of_lt v)
  have a := scaled j
  have u : 19≤2*r := by
    exact Nat.le_of_mul_le_mul_left
      (by omega : 2*2^(address j)*19≤2*2^(address j)*(2*r))
      (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
  have e : tick m-tick (2*j+1)=2*2^(address j)*(2*(r-10)+1) := by
    rw [show 2*(r-10)+1=2*r-19 by omega,Nat.mul_sub]
    omega
  have g := gap (returnAt p (tick m) (even m)) (r-10)
  simp only [←e,Rightmost,frame,normalized s t] at g
  constructor
  · have q := g.1
    unfold atPin
    simp only
    rw [show (-↑(tick (2*j+1)+offset j:Nat):Int)+↑(tick (2*j+1))-↑(tick m)=
          -↑(tick m+offset j:Nat) by omega]
    apply Ne.symm
    rw [show (-↑(tick (2*j+1)+offset j:Nat):Int)= -↑(tick m+offset j:Nat)+
      ↑(tick m-tick (2*j+1):Nat) by omega]
    exact q
  intro i hi
  unfold atPin at hi
  have z := g.2 (i+↑(tick (2*j+1))-↑(tick m)) (by omega)
  rw [show i+↑(tick (2*j+1))-↑(tick m)+↑(tick m-tick (2*j+1):Nat)=i by omega] at z
  exact z.symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Echo
