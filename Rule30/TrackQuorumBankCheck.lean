import Rule30.TrackQuorumBankCausal

/-! One bounded Boolean decision on a literal prefix. Only boot
dates no later than the end of the prefix are tested. The live
version in BankLive does not need to repeat this search. -/
namespace Rule30.TrackQuorum.Bank
open TrackLyric.West
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def discover (p : CTS.Program) (f : Stream) (k : Nat) :=
  let a := Probe.test p (restore p f)
  decide (a k=none) && (List.range k).all (fun j => decide (a j≠none))

def bell (p : CTS.Program) (d : Device) :=
  decide (d.reader.wait=some 0) && decide (Probe.delay p d.reader.view=none)

def ready (p : CTS.Program) (f : Stream) (t : Nat) :=
  (List.range t).any (fun k =>
    let b := Clock.boot p k
    decide (b≤t) && discover p f k && bell p (iterate p f b (t-b)))

def input (f : Stream) (t : Nat) := List.ofFn (fun i : Fin (t+1) => f i.val)

def check (p : CTS.Program) (a : List Bool) :=
  if a.isEmpty then false else ready p (fun i => a[i]?.getD false) (a.length-1)

theorem discovery (p : CTS.Program) (f : Stream) (k : Nat) :
    discover p f k=true ↔ Probe.found p (restore p f) k := by
  simp [discover,Probe.found,List.all_eq_true]

theorem listen (p : CTS.Program) (d : Device) : bell p d=true ↔ sounds p d := by
  simp [bell,sounds]

theorem earlier (p : CTS.Program) (k : Nat) : k<Clock.boot p k := by
  have t := Probe.timely p k
  have z := Station.sampled p k
  have a := (Station.timing p (3*k+2)).2
  omega

theorem result (p : CTS.Program) (f : Stream) (t : Nat) :
    ready p f t=true ↔ alarm p f t := by
  rw [reading]
  simp only [ready,List.any_eq_true,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq,discovery,listen]
  constructor
  · rintro ⟨k,_,⟨l,h⟩,b⟩
    exact ⟨k,_,h,(Nat.add_sub_of_le l).symm,b⟩
  rintro ⟨k,n,h,rfl,z⟩
  exact ⟨k,by have := earlier p k;omega,⟨by omega,h⟩,by rw [Nat.add_sub_cancel_left];exact z⟩

theorem accepts (p : CTS.Program) (f : Stream) (t : Nat) :
    check p (input f t)=true ↔ alarm p f t := by
  have l : (input f t).length=t+1 := List.length_ofFn
  rw [check,if_neg (by intro e;rw [List.isEmpty_iff] at e;rw [e,List.length_nil] at l;omega),l,Nat.add_sub_cancel,result]
  apply causal
  intro u a
  rw [List.getElem?_eq_getElem (by omega),Option.getD_some]
  simp only [input,List.getElem_ofFn]

theorem fixedBit (M : Two.CM.Table) (s : Two.CM.State) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program M) (Two.CM.start M s))
    (∃t,check Fixed.source (input (sample x) t)=true) ↔ Two.CM.Terminates M s :=
  (exists_congr (accepts Fixed.source _)).trans (fixed M s)

theorem twinBit (M : Two.CM.Table) (s : Two.CM.State) :
    let x := Twin.Fixed.row (Two.CM.program M) (Two.CM.start M s)
    (∃t,check Twin.Fixed.program (input (sample x) t)=true) ↔ Two.CM.Terminates M s :=
  (exists_congr (accepts Twin.Fixed.program _)).trans (twin M s)

end Rule30.TrackQuorum.Bank
