import Rule30.HiddenTileSirenWest

/-! Arbitrary finite programs on one pair of backgrounds.
The short reading continues forever after a passing list. -/
namespace Rule30.HiddenTile.Siren
open Curtain (Query detector report firstAt Fields questions value)
open Restart (Bits gap)

theorem correct (jobs : Bits → List Query) (w : Bits) :
    detector.eventually ((code jobs).row w) ↔ ∃ a∈jobs w, a.reports :=
  detects (initial jobs w)

theorem first (jobs : Bits → List Query) (w : Bits) (t : Nat) :
    firstAt ((code jobs).row w) t ↔ report (jobs w)=some t :=
  reading (initial jobs w) t

theorem falseAlarms (jobs : Bits → List Query) (w : Bits)
    (clear : ∀ a∈jobs w, ¬a.reports) :
    (∀ t, ¬detector.fires (run ((code jobs).row w) t)) ∧
      ∀ t, duration (jobs w)≤t →
        (Balance.detector.fires (run ((code jobs).row w) t) ↔ t%14=12) := by
  constructor
  · intro t f
    obtain ⟨a,m,h⟩ := (correct jobs w).mp ⟨t,f⟩
    exact clear a m h
  intro t h
  have e := rings (initial jobs w) clear (t-duration (jobs w))
  rwa [Nat.add_sub_of_le h] at e

def signed (fields : Bits → Fields) := code (fun w => questions (fields w))

theorem signedCorrect (fields : Bits → Fields) (w : Bits) :
    detector.eventually ((signed fields).row w) ↔ ¬∀ v∈fields w, value v=0 :=
  (correct _ _).trans (Curtain.any _)

theorem balanced (fields : Bits → Fields) (w : Bits)
    (h : ∀ v∈fields w, value v=0) :
    (∀ t, ¬detector.fires (run ((signed fields).row w) t)) ∧
      ∀ t, duration (questions (fields w))≤t →
        (Balance.detector.fires (run ((signed fields).row w) t) ↔ t%14=12) :=
  falseAlarms _ _ (fun q l e => (Curtain.any _).mp ⟨q,l,e⟩ h)

theorem cost (rs : Fields) :
    gap (width (questions rs))+duration (questions rs)≤586+55000*rs.flatten.length := by
  induction rs with
  | nil => change gap 108+0≤586+55000*0;decide
  | cons v rs ih =>
    rw [show questions (v::rs)=Curtain.pair v++questions rs by rfl,
      List.flatten_cons,List.length_append]
    by_cases e : v=[]
    · simpa [e,Curtain.pair] using ih
    have h : 0<v.length := by cases v <;> simp_all
    rw [Curtain.pair,if_neg (by simp [e])]
    simp only [List.cons_append,List.nil_append]
    rw [width,duration,width,duration,List.length_map]
    dsimp only
    unfold Curtain.time Curtain.size Curtain.budget gap at *
    omega

theorem space (fields : Bits → Fields) (w : Bits) :
    ((signed fields).data w).length≤39403+3630000*(fields w).flatten.length := by
  have h := cost (fields w)
  simp only [signed,code,List.length_ofFn,base,Curtain.top]
  unfold gap at h
  omega

theorem exterior (jobs : Bits → List Query) (w : Bits) (i : Int)
    (hi : Curtain.top (width (jobs w))≤i) :
    (code jobs).row w i=Station.code.right.read (i-Curtain.top (width (jobs w))).toNat := by
  have h := positive (jobs w)
  rw [Encoding.row]
  simp only [code,List.length_ofFn]
  split
  · rename_i b
    unfold base at b
    omega
  split
  · rename_i b
    unfold base at b
    omega
  apply congrArg Station.code.right.read
  unfold base
  omega

theorem independent (k : Nat) (rs : List Query) (u v : Bits) (b : Bool) (i : Int) :
    let j := Curtain.slot (u++b::v).length u.length
    let f := code (fun w => ⟨w,k⟩::rs)
    f.row (u++b::v) i=if j≤i ∧ i<j+8280 then (Balance.block b).testBit (i-j).toNat
      else f.row (u++false::v) i := by
  dsimp only
  have l : (u++b::v).length=(u++false::v).length := by simp
  let jobs := fun w : Bits => (⟨w,k⟩ : Query)::rs
  by_cases hi : i<Curtain.top (width (jobs (u++b::v)))
  · have e := startQuery (initial jobs (u++b::v))
    have f := startQuery (initial jobs (u++false::v))
    have d : duration (jobs (u++b::v))=duration (jobs (u++false::v)) := by
      unfold jobs
      rw [duration,duration,l]
    rw [d] at e
    exact Curtain.replace e f i hi
  have a := Curtain.places k u v b
  have h := (Curtain.reach k (u++b::v)).2.2
  unfold Curtain.entry at h
  have z : ¬(Curtain.slot (u++b::v).length u.length≤i ∧
      i<Curtain.slot (u++b::v).length u.length+8280) := by
    change ¬i<Curtain.top (Curtain.size (u++b::v).length) at hi
    omega
  have t : Curtain.top (width (jobs (u++false::v)))=Curtain.top (width (jobs (u++b::v))) := by
    unfold jobs
    rw [width,width,l]
  rw [if_neg z,exterior jobs _ _ (by omega),exterior jobs _ _ (by omega),t]

end Rule30.HiddenTile.Siren
