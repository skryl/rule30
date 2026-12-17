import Rule30.LampRelayDistinct
import Rule30.LampRelayPhysical

/-!
Two stationary tests. A single literal word recognizes low transfers
with changed operands. A Boolean function of a fixed window recognizes
high transfers that overwrite their own source. Either test, alone,
reports the true answer indefinitely and stays silent on false.
-/
namespace Rule30.Quick.LampRelay

open Seven.Jump (time saved)
open LampNand (transferOf)
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

variable (n : Nat) (g : Fin 16) (a b : Bool) (w : List Bool)

theorem reportsLiteral (t : Nat) :
    literal.fires (run ((code n g).row (a::b::w)) t) ↔ Program.value g a b=true ∧
      ∃ i, t=4263+70*n+8*i ∧ transferOf false (word (memory n g a b (saved w)) i)=true := by
  rw [encoded,low,show launch n=4263+70*n by unfold launch time;omega]

theorem detects :
    literal.eventually ((code n g).row (a::b::w)) ↔ Program.value g a b=true := by
  constructor
  · rintro ⟨r,e⟩
    exact ((reportsLiteral n g a b w r).mp e).1
  intro h
  obtain ⟨r,_,_,e,_⟩ := (live n g a b (saved w) 0).mp h
  exact ⟨r,by rw [encoded];exact e⟩

theorem provenance {t : Nat} (e : literal.fires (run ((code n g).row (a::b::w)) t)) :
    4271+70*n≤t ∧ Decision (run ((code n g).row (a::b::w)) (t-8)) := by
  rw [encoded] at e ⊢
  rw [show 4271+70*n=launch n+8 by unfold launch time;omega]
  exact physical n g a b (saved w) e

/-- A fresh observer can join at any ordinary tick. The two reported
dates need not be the same, and each test works independently. -/
theorem listening (t : Nat) :
    let z := (code n g).row (a::b::w)
    let d := max t (4263+70*n)
    Program.value g a b=true ↔
    (∃ r, t≤r ∧ r<d+1208 ∧ literal.fires (run z r) ∧ Decision (run z (r-8))) ∧
    (∃ s, t≤s ∧ s<d+1216 ∧ alarm (run z s) ∧ LampRenew.Overwrite (run z s)) := by
  dsimp only
  rw [encoded,show 4263+70*n=launch n by unfold launch time;omega,
    ←live,←window,and_self]

theorem stores {c d : Bool} {v : List Bool} (t : Nat)
    (h : ∀ i : Int, 9+↑t≤i → run ((code n g).row (a::b::w)) t i=
      run ((code n g).row (c::d::v)) t i) :
    a=c ∧ b=d ∧ w=v := by
  rw [encoded,encoded] at h
  exact recover n g a b w t h

theorem differentPeriods {m : Nat} (l : m<n) (f : Fin 16) :
    (code n g).left≠(code m f).left := by
  intro eq
  let u := (code n g).start [false,false]
  let v := (code m f).start [false,false]
  apply distinctInput l g f false false false false (saved []) (saved []) (u-1) (v-u)
  intro i hi
  rw [←encoded,←encoded,Encoding.row,Encoding.row,
    if_pos (show i<u by omega),if_pos (show i+(v-u)<v by omega),eq]
  change (code m f).left.read ((u-i-1).toNat)=(code m f).left.read ((v-(i+(v-u))-1).toNat)
  rw [show v-(i+(v-u))-1=u-i-1 by omega]

/-- No common finite observation time suffices, even at a single
fixed gate. The two rows differ at only one site, outside the past
cone of any prescribed bounded observation through that time. -/
theorem horizon (t k : Nat) (w : List Bool) :
    ∃ (off on : Row) (j : Int), ↑t+↑k<j ∧ off j=false ∧ on j=true ∧
      (∀ i, i≠j → off i=on i) ∧
      (∀ r≤t, ∀ i≤(k:Int), run off r i=run on r i) ∧
      ¬literal.eventually off ∧ (∀ r≤t, ¬literal.fires (run on r)) ∧
      ∀ r, ∃ s, r≤s ∧ literal.fires (run on s) ∧ Decision (run on (s-8)) := by
  let n := t+k
  let off := (code n 6).row (false::false::w)
  let on := (code n 6).row (true::false::w)
  let j := first n 6
  have a := remote n 6
  have l : (t:Int)+↑k<j := by unfold j;unfold n at *;omega
  have e (i : Int) (p : i≠j) : off i=on i := by
    unfold off on
    rw [literalInput n 6 true false w,if_neg p]
    by_cases q : i=second n 6
    · rw [if_pos q,literalInput n 6 false false w,if_neg p,if_pos q]
    rw [if_neg q]
  have same (r : Nat) (i : Int) (h : i+↑r<j) : run off r i=run on r i := by
    induction r generalizing i with
    | zero => exact e i (by omega)
    | succ r ih =>
      rw [run,run,step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
  refine ⟨off,on,j,l,?_,?_,e,fun r hr i hi => same r i (by omega),?_,?_,?_⟩
  · unfold off j;rw [literalInput n 6 false false w,if_pos rfl]
  · unfold on j;rw [literalInput n 6 true false w,if_pos rfl]
  · unfold off;rw [detects];decide
  · intro r h d
    have m := (provenance n 6 true false w d).1
    unfold n at m
    omega
  intro r
  obtain ⟨⟨s,h,_,d,v⟩,_⟩ := (listening n 6 true false w r).mp (by decide)
  exact ⟨s,h,d,v⟩

end Rule30.Quick.LampRelay
