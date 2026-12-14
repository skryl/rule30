import Rule30.TappedCycle
import Rule30.TappedRoute

/-!
Check dependence using a replacement at the first selective write.
The other taps are held fixed, including both destinations. The
altered bit can include its finite code in the intervening sites.
Both outcomes reverse. The next operation follows the changed one
of these two outputs and reverses its destination in turn.
-/
namespace Rule30.Ruler.Tapped.Flow

def start (x : Row) (j : Nat) := frame x (period j*(inspect x j).wait)
def finish (x : Row) (j : Nat) := frame x (duration x j)
def write (x : Row) (j s : Nat) := frame x (period j*s)

def Performs (x : Row) (j : Nat) :=
  let w := start x j
  let y := finish x j
  w (address j)=x (address j) ∧
  y (other j)=(w (other j) ^^ x (address j)) ∧
  y (address (j+1))=(w (address (j+1)) ^^ !x (address j))

theorem real (t j : Nat) : Performs (frame seed t) j := by
  let q := tracks t j
  obtain ⟨a,_⟩ := selected q
  obtain ⟨c,d⟩ := writes q
  have zero : q.a 0=frame seed t (address j) := by
    change frame seed (t+period j*0) _=_
    rw [Nat.mul_zero,Nat.add_zero];rfl
  unfold Performs
  dsimp only
  rw [start,finish,duration,inspect_frame,← add,← add,
    show address (j+1)=ruler.fromSite (2*j+2) by rw [address,Nat.mul_succ]]
  rw [← zero]
  exact ⟨a,c,d⟩

theorem same_step {x y : Row} {j : Nat}
    (h : ∀ i ≥ address (j+1), x i=y i) :
    inspect x j=inspect y j ∧ (Performs x j ↔ Performs y j) := by
  obtain ⟨p,q⟩ := order j
  have v : inspect x j=inspect y j := by
    apply online
    intro n _
    dsimp only [observe]
    rw [same h _ (address j) (by omega),same h _ (other j) (by omega),
      same h _ (address (j+1)) (by omega)]
  refine ⟨v,?_⟩
  unfold Performs start finish duration
  dsimp only
  rw [v,h (address j) (by omega),same h _ (address j) (by omega),
    same h _ (other j) (by omega),same h _ (other j) (by omega),
    same h _ (address (j+1)) (by omega),same h _ (address (j+1)) (by omega)]

theorem follows {t j : Nat} {x : Row}
    (h : ∀ i ≥ address (j+1), x i=frame seed t i)
    (b : x (other j)=(inspect x j).setting.base) :
    let y := write x j (inspect x j).setting.stride
    y (other j)=(x (other j) ^^ x (address j)) ∧
    y (address (j+1))=(x (address (j+1)) ^^ !x (address j)) := by
  obtain ⟨u,v⟩ := order j
  have a := (same_step h).1
  rw [a,h (other j) (by omega),inspect_frame] at b
  dsimp only
  rw [write,a,inspect_frame,same h _ (other j) (by omega),
    same h _ (address (j+1)) (by omega),h _ (by omega : address (j+1)≤other j),
    h _ (by omega : address (j+1)≤address j),h _ (Int.le_refl _),← add]
  let q := tracks t j
  have eq := programmed q 0
  have at0 : q.b 0=(config q).base := by
    change frame seed (t+period j*0) (other j)=_
    rw [Nat.mul_zero,Nat.add_zero]
    exact b
  have r := eq at0
  have c : q.a 0=frame seed t (address j) := by
    change frame seed (t+period j*0) _=_
    rw [Nat.mul_zero,Nat.add_zero];rfl
  have d : q.d 0=frame seed t (address (j+1)) := by
    change frame seed (t+period j*0) _=_
    rw [Nat.mul_zero,Nat.add_zero,address,Nat.mul_succ]
  rw [Nat.zero_add,at0,c,d] at r
  rw [b,show address (j+1)=ruler.fromSite (2*j+2) by rw [address,Nat.mul_succ]]
  exact r

theorem replace (t j : Nat) :
    ∃ x r, OneTap ruler (2*j) (frame seed t) x ∧
      (∀ i, i≤address (j+2) ∨ address j<i → x i=frame seed t i) ∧
      (∀ i ≥ address (j+2), x i=frame seed (t+period j*r) i) := by
  obtain ⟨r,_,odd,h⟩ := align ruler (2*j) t 4
  obtain ⟨one,bound⟩ := single ruler (2*j) t odd h
  refine ⟨patch ruler (2*j) t 4 r,r,one,?_,?_⟩
  · intro i hi
    rw [address,address,show 2*(j+2)=2*j+4 by omega] at hi
    exact (bound i hi).resolve_right (by decide)
  intro i hi
  rw [address,show 2*(j+2)=2*j+4 by omega] at hi
  rw [patch,if_pos hi];rfl

theorem read_mark (k j : Nat) :
    let x := phase k
    let w := ready x j
    ∃ t, w=frame seed t ∧ (inspect w j).setting=(issue x j).setting ∧
      w (other j)=(inspect w j).setting.base ∧
      state x (j+1)=write w j (inspect w j).setting.stride := by
  let x := phase k
  have eq : ready x j=frame seed (absolute k j+period j*(issue x j).wait) := by
    rw [ready,show state x j=frame seed (absolute k j) from current k j,← add]
  have v : (inspect (ready x j) j).setting=(issue x j).setting := by
    rw [eq,same_config,← current];rfl
  refine ⟨_,eq,v,?_,?_⟩
  · exact (performed k j).2.1.trans (congrArg Setting.base v.symm)
  change state x (j+1)=write (ready x j) j (inspect (ready x j) j).setting.stride
  rw [state_step,v,write,ready,← add,← Nat.mul_add]
  rfl

/-- An input diagnostic on the very write that feeds the next group.
The same length write has both results reversed. At the next group
the two runs then write opposite destinations. -/
theorem coupled (k j : Nat) :
    let x := phase k
    let w := ready x j
    let y := state x (j+1)
    let s := (issue x j).setting.stride
    ∃ z, OneTap ruler (2*j) w z ∧
      (∀ i, i≤address (j+2) ∨ address j<i → z i=w i) ∧
      (inspect z j).setting=(issue x j).setting ∧
      let v := write z j s
      y (other j)≠v (other j) ∧
      y (address (j+1))≠v (address (j+1)) ∧
      Performs y (j+1) ∧ Performs v (j+1) ∧
      (issue x (j+1)).active≠(inspect v (j+1)).active := by
  let x := phase k
  let w := ready x j
  let y := state x (j+1)
  let s := (issue x j).setting.stride
  obtain ⟨t,eq,p,b,u⟩ := read_mark k j
  change w=frame seed t at eq
  change (inspect w j).setting=(issue x j).setting at p
  change w (other j)=(inspect w j).setting.base at b
  change y=write w j (inspect w j).setting.stride at u
  obtain ⟨z,r,one,bound,match_z⟩ := replace t j
  rw [← eq] at one bound
  have common : ∀ i ≥ address (j+1), z i=frame seed (t+period j*r) i := by
    intro i hi
    have a := order (j+1)
    exact match_z i (by change address (j+1+1)≤i;omega)
  have same_cfg : (inspect z j).setting=(inspect w j).setting := by
    rw [(same_step common).1,same_config,eq]
  have zA : z (address j)= !w (address j) := by
    simpa [address] using one (2*j)
  have zB : z (other j)=w (other j) := by
    simpa [other] using one (2*j+1)
  have zD : z (address (j+1))=w (address (j+1)) := by
    simpa [address,Nat.mul_succ] using one (2*j+2)
  let v := write z j s
  have zp := follows common (zB.trans (b.trans (congrArg Setting.base same_cfg.symm)))
  have wp := follows (t:=t) (j:=j) (x:=w) (fun i _ => by rw [eq]) b
  rw [same_cfg] at zp
  have both : y (other j)≠v (other j) ∧ y (address (j+1))≠v (address (j+1)) := by
    unfold v s
    rw [←p,u,wp.1,wp.2,zp.1,zp.2,zA,zB,zD]
    simp
  have real_y : Performs y (j+1) := by
    rw [show y=frame seed (absolute k (j+1)) from current _ _]
    exact real _ _
  have real_z : Performs v (j+1) := by
    have a := same_step (j:=j+1) (same match_z (period j*s))
    rw [←add] at a
    exact a.2.mpr (real _ _)
  refine ⟨z,one,bound,same_cfg.trans p,both.1,both.2,real_y,real_z,?_⟩
  change (inspect y (j+1)).active≠(inspect v (j+1)).active
  rw [(first_control y _).1,(first_control v _).1]
  exact both.2

end Rule30.Ruler.Tapped.Flow
