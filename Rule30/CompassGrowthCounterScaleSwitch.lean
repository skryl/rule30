import Rule30.CompassGrowthCounterScaleDecode

/-!
The opposite completed selector can enter a whole different
unbounded orbit under the same observer. This diagnostic changes
a finite interval of lower data, not necessarily just one site.
The upper region containing the balances remains unchanged.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale
open Ruler (frame add)
open Stop (odd)
open Stop.Wave (tip)

def stamp (m : Nat) (b : Bool) := dial m b*period m+finish m
def basis (m : Nat) (b : Bool) := frame Rule30.Counter.one (stamp m b)
def post (m : Nat) (b : Bool) := frame (basis m b) (lag m)

/-- The actual observer after waiting for the second write. -/
def resume (z : Row) (m : Nat) : Row × Nat :=
  let w := Command.copy (!z (aux m))
  (frame z (delay m w-lag m),select m w)

theorem canonical (m : Nat) : basis m (odd m)=row (test m) := by
  rw [basis,stamp,normal]
  simp [row,time,test,base,Place.mass,Place.side,age,Place.left]

theorem twin {m : Nat} (h : 0<m) (b : Bool) :
    let z := basis m b
    Stop.Live (sheet m) z false (finish m) ∧ z (aux m)=b ∧
      post m b (aux m)=(!b) := by
  let q := sheet m
  let y := 2*(3*m/2)+b.toNat-2
  have u : Stop.launch (y+1) 0 false=dial m b := by
    cases b <;> simp [Stop.launch,dial,y] <;> omega
  have v : odd y=b := by
    cases b <;> simp [odd,y] <;> omega
  have t : Stop.Wave.later q y (Stop.Wave.last q)=basis m b := by
    rw [Stop.Wave.later,Stop.row,Stop.Wave.last,Stop.time,u,Nat.mul_comm]
    rfl
  obtain ⟨g,p,c⟩ := Stop.Wave.marker q y
  rw [t] at g
  rw [t,v] at c
  have d := (Stop.Wave.delivered q y).2
  rw [Stop.Wave.result,t,v] at d
  exact ⟨g,c,d⟩

theorem twin_read {m : Nat} (h : 0<m) (b : Bool) :
    read (basis m b) m=report (test m) ∧ watch (basis m b) m=.copy b := by
  obtain ⟨g,_,d⟩ := twin h b
  have a : basis m b (ray m)=false := g.2.1
  have f : basis m b (ray m+2)=true := g.2.2.1.trans (decide_eq_true rfl)
  have v : written (basis m b) m=true := g.2.2.2.trans
    (by change (false ^^ basis m b (ray m+2))=true;rw [f];rfl)
  have c : choose (basis m b) m=b := by
    change (!post m b (aux m))=b
    rw [d,Bool.not_not]
  constructor
  · rw [read,Stop.live_read _ g,a]
    simp [report,test]
  rw [watch,done,a,v,c];rfl

theorem separated_basis {m : Nat} (h : 0<m) :
    Rightmost (basis m true) (basis m false) (aux m) := by
  let q := sheet m
  let y := 2*(3*m/2)-1
  have g := Stop.Wave.shifted q y (Stop.Wave.last q)
  have a : Stop.Wave.later q y (Stop.Wave.last q)=basis m true := by
    have e : Stop.launch (y+1) 0 false=dial m true := by
      simp [Stop.launch,y,dial];omega
    rw [Stop.Wave.later,Stop.row,Stop.Wave.last,Stop.time,e,Nat.mul_comm]
    rfl
  have b : Stop.row q y (Stop.Wave.last q)=basis m false := by
    have e : Stop.launch y 0 false=dial m false := by
      simp [Stop.launch,y,dial];omega
    rw [Stop.row,Stop.Wave.last,Stop.time,e,Nat.mul_comm]
    rfl
  rw [a,b] at g
  exact g

theorem apart {m : Nat} (h : 0<m) (b : Bool) :
    Rightmost (post m (!b)) (post m b) (aux m) := by
  have a := Ruler.front (separated_basis h) (lag m)
  cases b
  · exact a
  exact ⟨Ne.symm a.1,fun i e => (a.2 i e).symm⟩

theorem finite {m : Nat} (h : 0<m) (b : Bool) :
    ∃ l : Int, ∀ i : Int, i<l ∨ aux m<i → post m (!b) i=post m b i := by
  let n := stamp m false+stamp m true+lag m
  have e (v : Bool) (i : Int) (u : i< -2*(n:Int)) : post m v i=false := by
    rw [post,basis,←add,frame]
    apply (Center.single.after _).2
    cases v <;> unfold n at u <;> omega
  refine ⟨-2*(n:Int),fun i l => ?_⟩
  rcases l with u|u
  · rw [e _ _ u,e _ _ u]
  exact (apart h b).2 _ u

theorem room_both {m : Nat} (h : 2≤m) (b : Bool) :
    m<route m b ∧ stamp m b+lag m<time (returnTo (route m b) b) := by
  have a : m<route m b := by unfold route;omega
  have s := separated a
  have e := limits (m:=m) (by omega)
  have gap : finish m+lag m≤2*period m := by
    let q := sheet m
    have g : q.d.finish 1<q.d.period 1 := (q.d.bounds 1).2.2
    have t : q.d.period 1=2*period m := q.d.double 0
    change finish m+(q.d.finish 1-finish m+1)≤2*period m
    omega
  have f := interval (room (show 0<route m b by omega) b)
  have k : dial m b*period m≤low m+3*period m := by
    rw [low,←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by cases b <;> simp [dial] <;> omega)
  change low (route m b)<time (returnTo (route m b) b) ∧ _ at f
  unfold stamp
  exact ⟨a,by omega⟩

theorem resume_at {m : Nat} (h : 2≤m) (b : Bool) :
    let n := route m b
    let u := returnTo n b
    resume (post m b) m=(row u,n) ∧
      follow (basis m b,m)=(row u,n) := by
  have a : 0<m := by omega
  have e := (room_both h b).2
  have f : delay m (.copy b)=time (returnTo (route m b) b)-stamp m b := rfl
  have g : stamp m b+delay m (.copy b)=time (returnTo (route m b) b) := by omega
  have w := (twin_read a b).2
  have d := (twin a b).2.2
  dsimp only
  rw [resume,d,Bool.not_not]
  simp only [follow,w,select]
  simp only [post,basis,←add]
  rw [show stamp m b+lag m+(delay m (.copy b)-lag m)=time (returnTo (route m b) b)
    by omega,g]
  exact ⟨rfl,rfl⟩

theorem alternate {m : Nat} (h : 2≤m) (k : Nat) :
    let b := !odd m
    let n := route m b
    let z := post m b
    let u := returnTo n b
    let s := iterateSource follow (resume z m) k
    Rightmost z (frame (row (test m)) (lag m)) (aux m) ∧
      n≠grow m ∧ s=(row (visit u k),(visit u k).mass) ∧
      read s.1 s.2=iterateSource (Two.step (program false)) (report u) k := by
  let b := !odd m
  have a := apart (show 0<m by omega) (odd m)
  change Rightmost (post m b) (frame (basis m (odd m)) (lag m)) (aux m) at a
  rw [canonical] at a
  have e := (room_both h b).1
  have p := room (show 0<route m b by omega) b
  obtain ⟨g,_,f,d⟩ := traces p k
  refine ⟨a,?_,?_⟩
  · cases c : odd m <;> simp [grow,route,c]
  dsimp only
  rw [(resume_at h _).1]
  exact ⟨f,by rw [show iterateSource follow (row (returnTo (route m b) b),route m b) k=
    (row (visit (returnTo (route m b) b) k),(visit (returnTo (route m b) b) k).mass) from f]
              exact (readout g).trans d⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale
