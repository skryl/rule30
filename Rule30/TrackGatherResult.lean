import Rule30.TrackGatherEdges

/-! One common period, decision cell and receiver appointment
for the entire family at each width. The chosen input
ray starts low, regardless of the chosen word. -/
namespace Rule30.TrackGather
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal hiding start period
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track hiding address
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500
open TrackSync (Good payload table size index address pin start duration)

open TrackReturn (Batch floorTime jump depth)
open TrackSync (origin period message words)

open Queue.Flare.Focus.Path (elapsed)
open Solo.Gate (port entry)

theorem rate (h : Nat) : period h=2^(96+size h) := by
  rw [period,TrackSync.width,show (Queue.Fast.raw table).length=96 by decide]
  congr 1;omega

theorem common (h m n : Nat) :
    let T := capture h m
    let J := port T n
    ∀(v : Batch h) (b : Bool),
      let w := v.word b
      let c := computer v b m n
      let E := elapsed table (Weave.input w)
      let d := earlyAt v b
      let i := point v b m n
      let k := index h
      c.P=2^(96+size h) ∧ c.tap (3*k+1)+↑T=J ∧ c.x (J-↑T)=false ∧
      period h*E k<d ∧ d<period h*E (k+1) ∧ d<T ∧
      (queue payload w k).head?=some (!b) ∧ run c.x d i=b ∧
      run c.x T J=b ∧ (∀z : Row,(∀j>i,z j=run c.x d j) → run z (T-d) J=z i) ∧
      (Welcome.seen c.x ↔ Weave.Stops (machine payload).compile (false,w)) ∧
      (b=false → Welcome.Arrival c.x (Welcome.arrival T n)) ∧ (b=true → Welcome.quiet c.x) := by
  intro T J v b
  have a := placed v b m n
  have d : J-↑T=(computer v b m n).tap (pin h) := by unfold J T;omega
  rw [d]
  exact ⟨(mounted v b m n).trans (rate h),a,commonLow v b m n,(inside v b m).1,(inside v b m).2.1,
    (inside v b m).2.2,(v.allowed b).reached,source v b m n,late v b m n,transferAt v b m n,
    (alarm v b m n).1,(alarm v b m n).2.2⟩

theorem cover {h : Nat} (w : Word) (s : w.length=size h)
    (x : w[0]?=some false) (z : w[2^h*4]?=some false) :
    ∃v : Batch h,∃b,v.word b=w := by
  have p := Nat.two_pow_pos h
  have a : 2^h*2<w.length := by rw [s,size];omega
  let l := w.take (2^h*2)
  let r := w.drop (2^h*2+1)
  have k : l.length=2^h*2 := List.length_take_of_le (by omega)
  have g (b : Bool) : Good h (l++b::r) b := by
    apply TrackSync.accepted
    · rw [List.length_append,List.length_cons,k]
      unfold r;rw [List.length_drop];omega
    · rw [List.getElem?_append_left (by omega)]
      exact (List.getElem?_take_of_lt (by omega)).trans x
    · rw [List.getElem?_append_right (by omega),k,Nat.sub_self];rfl
    rw [List.getElem?_append_right (by omega),k,
      show 2^h*4-2^h*2=(2^h*2-1)+1 by omega,List.getElem?_cons_succ]
    unfold r
    rw [List.getElem?_drop,show 2^h*2+1+(2^h*2-1)=2^h*4 by omega,z]
  refine ⟨⟨l,r,k,g⟩,w[2^h*2],?_⟩
  change w.take (2^h*2)++w[2^h*2]::w.drop (2^h*2+1)=w
  rw [←List.drop_eq_getElem_cons a,List.take_append_drop]

end Rule30.TrackGather
