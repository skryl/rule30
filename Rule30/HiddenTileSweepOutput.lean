import Rule30.HiddenTileSweepCode

/-! If every shortfall is at most one, the entire trace of the
detector is an explicit list of single ticks. This includes an
arbitrary supplied sequence of NORs of unrestricted bit strings. -/
namespace Rule30.HiddenTile.Sweep
open Curtain (Query detector time Fields questions value)
open Restart (Bits gap)
open Siren (base)

def atMostOne (rs : List Query) := ∀ q∈rs, q.threshold≤q.word.count true+1

def tickAt (q : Query) := time q.threshold q.word.length-170
def signals : List Query → List Nat
  | [] => []
  | q::rs =>
    let tail := (signals rs).map (period q rs+·)
    if q.word.count true<q.threshold then tickAt q::tail else tail

theorem inRange (q : Query) (rs : List Query) : tickAt q<period q rs := by
  unfold tickAt period delay time Curtain.budget
  omega

theorem next {q : Query} {rs : List Query} (h : atMostOne (q::rs)) : atMostOne rs :=
  fun a e => h a (by simp [e])

theorem pulse (q : Query) (rs : List Query) (t : Nat) :
    t∈signals (q::rs) ↔
      (q.reports ∧ t+170=time q.threshold q.word.length) ∨
      ∃ u∈signals rs, period q rs+u=t := by
  rw [signals]
  have f : t=tickAt q ↔ t+170=time q.threshold q.word.length := by
    unfold tickAt time Curtain.budget
    omega
  split
  · rename_i l
    simp [List.mem_map,Query.reports,l,f]
  rename_i l
  simp [List.mem_map,Query.reports,l]

theorem signal {p : Nat} {x : Row} {rs : List Query} (a : State p rs x)
    (h : atMostOne rs) (t : Nat) :
    detector.fires (run x t) ↔ t∈signals rs := by
  induction rs generalizing x t with
  | nil => exact iff_of_false (Siren.Active.silent a t) (by simp [signals])
  | cons q rs ih =>
    rw [pulse]
    by_cases early : t<period q rs
    · rw [(ready a).exact (valid p rs) (long rs) (h q (by simp)) early]
      exact (or_iff_left (by rintro ⟨u,_,b⟩;omega)).symm
    have prior := inRange q rs
    have gone : ¬(q.reports ∧ t+170=time q.threshold q.word.length) := by
      unfold tickAt at prior
      omega
    rw [or_iff_right gone]
    have z := ih (advance a) (next h) (t-period q rs)
    rw [←run_add,Nat.add_sub_of_le (by omega : period q rs≤t)] at z
    rw [z]
    constructor
    · exact fun b => ⟨_,b,by omega⟩
    rintro ⟨u,b,g⟩
    rwa [show t-period q rs=u by omega]

theorem everyTick (jobs : Bits → List Query) (w : Bits) (h : atMostOne (jobs w)) (t : Nat) :
    detector.fires (run ((code jobs).row w) t) ↔ t∈signals (jobs w) :=
  signal (initial jobs w) h t

def gates (fields : Fields) : List Query := fields.map (fun w => ⟨w,1⟩)

theorem nor (fields : Bits → Fields) (w : Bits) (t : Nat) :
    detector.fires (run ((code (fun v => gates (fields v))).row w) t) ↔
      t∈signals (gates (fields w)) := by
  apply everyTick
  intro q h
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
  dsimp only
  omega

def signed (fields : Bits → Fields) := code (fun w => questions (fields w))

theorem signedCorrect (fields : Bits → Fields) (w : Bits) :
    detector.eventually ((signed fields).row w) ↔ ¬∀ v∈fields w, value v=0 :=
  (correct _ _).trans (Curtain.any _)

theorem cost (rs : Fields) :
    gap (Siren.width (questions rs))+duration (questions rs)≤586+59000*rs.flatten.length := by
  induction rs with
  | nil => change gap 108+0≤586+59000*0;decide
  | cons v rs ih =>
    rw [show questions (v::rs)=Curtain.pair v++questions rs by rfl,
      List.flatten_cons,List.length_append]
    by_cases e : v=[]
    · simpa [e,Curtain.pair] using ih
    have h : 0<v.length := by cases v <;> simp_all
    rw [Curtain.pair,if_neg (by simp [e])]
    simp only [List.cons_append,List.nil_append]
    rw [Siren.width,duration,duration]
    unfold period delay
    rw [Siren.width]
    simp only [List.length_map]
    unfold time Curtain.size Curtain.budget gap loss at *
    omega

theorem space (fields : Bits → Fields) (w : Bits) :
    ((signed fields).data w).length≤39403+3894000*(fields w).flatten.length := by
  have h := cost (fields w)
  simp only [signed,code,List.length_ofFn,base,Curtain.top]
  unfold gap at h
  omega

end Rule30.HiddenTile.Sweep
