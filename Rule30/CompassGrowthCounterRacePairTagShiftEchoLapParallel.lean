import Rule30.CompassGrowthCounterRacePairTagShiftEchoLapReader

/-!
Each bit can instead be sampled on its own unit-speed path.
No finite array of slower point probes can catch the indicated
contacts. If no probe ever moves more than one cell east, at
least one path per payload position is needed. This is a bound
for the specified raw contacts. It gives no bound for other encodings.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap
namespace Parallel

abbrev Path := Nat → Int

def ray (n m j : Nat) : Path :=
  fun t => Payload.port n (m+1)+↑t-↑(22*j+1:Nat)
def limited (p : Path) := ∀t,p (t+1)≤p t+1
def catches (p : Path) (n m c j k : Nat) :=
  p (time c j k)=site n m c k
def recurring (p : Path) (n m c j : Nat) :=
  ∀K,∃k,K≤k ∧ catches p n m c j k

variable {n m c i j k u t z : Nat} {p : Path} {b : Bool} {v : Stream}

theorem beams (a : prepared n m c b v) (l : j≤m) (k : Nat) :
    let q := ray n m j
    let T := time c j k
    (∀t,q (t+1)=q t+1) ∧ q T=site n m c k ∧
      run (row n m c b v) T (q T)=v j ∧
      ∀d,edit n m c b v j d T (q T)=if d≤delay c*k then !v j else v j := by
  dsimp only
  have h : ray n m j (time c j k)=site n m c k := by
    rw [ray,time_eq,site,station];omega
  rw [h]
  exact ⟨fun _ => by rw [ray,ray];omega,rfl,raw a l k,intervened a l k⟩

theorem offset (l : limited p) (h : u≤t) : p t-↑t≤p u-↑u := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Int.le_refl _
  | succ d ih =>
    rw [←Nat.add_assoc]
    have q := l (u+d)
    omega

theorem follows (l : limited p) (a : 0<c) (h : recurring p n m c j)
    (e : catches p n m c j k) (q : time c j k≤t) :
    p t=ray n m j t := by
  obtain ⟨d,g,f⟩ := h t
  have x : t≤time c j d := by
    rw [time_eq]
    have r := Nat.mul_le_mul_right d (show 1≤delay c by unfold delay;omega)
    omega
  have v := offset l q
  have w := offset l x
  rw [catches] at e f
  rw [e,time_eq,site,station] at v
  rw [f,time_eq,site,station] at w
  unfold ray;omega

theorem necessary (l : limited p) (a : 0<c) (h : recurring p n m c j) :
    ∃T,∀t≥T,p t=ray n m j t ∧ p (t+1)=p t+1 := by
  obtain ⟨k,_,e⟩ := h 0
  refine ⟨_,fun t q => ⟨follows l a h e q,?_⟩⟩
  rw [follows l a h e (show time c j k≤t+1 by omega),follows l a h e q,ray,ray]
  omega

theorem exclusive (l : limited p) (a : 0<c) (h : recurring p n m c j)
    (f : recurring p n m c i) : j=i := by
  obtain ⟨s,y⟩ := necessary l a h
  obtain ⟨t,x⟩ := necessary l a f
  have e := (y (s+t) (by omega)).1
  rw [(x _ (by omega)).1,ray,ray] at e
  omega

theorem one_path (q : Nat → Path)
    (a : ∀K,∃k,K≤k ∧ ∃i<z,catches (q i) n m c j k) :
    ∃i<z,recurring (q i) n m c j := by
  induction z with
  | zero =>
    obtain ⟨_,_,_,l,_⟩ := a 0
    omega
  | succ z ih =>
    by_cases e : recurring (q z) n m c j
    · exact ⟨z,by omega,e⟩
    rw [recurring] at e
    obtain ⟨u,h⟩ := Classical.not_forall.mp e
    have f : ∀K,∃k,K≤k ∧ ∃i<z,catches (q i) n m c j k := by
      intro K
      obtain ⟨k,r,i,p,g⟩ := a (K+u)
      refine ⟨k,by omega,i,?_,g⟩
      by_cases b : i=z
      · subst i
        exact (h ⟨k,by omega,g⟩).elim
      omega
    obtain ⟨i,l,p⟩ := ih f
    exact ⟨i,by omega,p⟩

private theorem count (f : Nat → Nat) (h : ∀i<m,f i<z)
    (e : ∀i<m,∀j<m,f i=f j → i=j) : m≤z := by
  induction m generalizing f z with
  | zero => omega
  | succ m ih =>
    have a := h m (by omega)
    let g := fun i => if f i<f m then f i else f i-1
    have q (i : Nat) (l : i<m) : f i≠f m := fun t =>
      (Nat.ne_of_lt l) (e i (by omega) m (by omega) t)
    have y : m≤z-1 := by
      apply ih g
      · intro i l
        have t := h i (by omega)
        have v := q i l
        unfold g;split <;> omega
      intro i l j u p
      have b := q i l
      have d := q j u
      apply e i (by omega) j (by omega)
      unfold g at p
      split at p <;> split at p <;> omega
    omega

theorem sharp (a : 0<c) (q : Nat → Path) (l : ∀i<z,limited (q i))
    (h : ∀j≤m,∀k,∃i<z,catches (q i) n m c j k) :
    m+1≤z := by
  have p : ∀j,∃i,j≤m → i<z ∧ recurring (q i) n m c j := by
    intro j
    by_cases e : j≤m
    · obtain ⟨i,x,y⟩ := one_path (n:=n) (m:=m) (c:=c) (z:=z) (j:=j)
        q (fun K => ⟨K,Nat.le_refl _,h j e K⟩)
      exact ⟨i,fun _ => ⟨x,y⟩⟩
    exact ⟨0,fun r => (e r).elim⟩
  obtain ⟨f,e⟩ := Classical.skolem.mp p
  apply count f (fun i g => (e i (by omega)).1)
  intro i u j v d
  have b := e i (by omega)
  rw [d] at b
  exact exclusive (l _ b.1) a b.2 (e j (by omega)).2

end Parallel

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
