import Rule30.TrackFlagFixed

/-! Two million literal input bits shared by every Twin.Fixed source.
For the first frame, the nonzero live addresses other than the bare
odd lane are beyond four times the base. Stop and rest are all low. -/
namespace Rule30.TrackFlag.Fixed
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word)
open scoped List
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

def stripe : Word := true::Z 262143
def banner : Word := Z 86 ++ stripe

section
variable {α : Type} (a : Alphabet α) (c : Controller α) (h : a.B=65536)
include h

theorem firstBit : (a.program c)[0]?=some true := by
  have f := a.read c (l:=.odd) (s:=.junk) rfl
  have v := congrArg (fun u : Word => u[0]?) f
  dsimp only at v
  have n : 0<a.room c .odd := by
    have z := a.capacity_pos c
    rw [Alphabet.room,Alphabet.size,h,Lane.stride]
    omega
  have addr : Lane.odd.addr a.B (a.place .junk)=0 := by rw [h,Alphabet.place];decide
  rw [addr,pick_at_of_pos (Lane.odd.positive a.base),Nat.mul_zero,Nat.add_zero,
    Alphabet.payload,if_pos (by rfl : live .odd=true),List.getElem?_replicate,if_pos n] at v
  exact v

theorem evenZero (s : Sym α) (g : s≠.junk) :
    (a.payload c .even s)[0]?=some false := by
  have e : a.front .even s=0 := by
    have t := a.inside s
    rw [h] at t
    rw [Alphabet.front,h,Lane.stride,Lane.offset]
    omega
  have w := a.positive (parts_left c .even s)
  obtain ⟨v,f⟩ := frame_left [true] (L:=width c a.B (parts c .even s).1)
    (show 1≤a.place (parts c .even s).1 from w)
  have z : a.left c .even s=Z 1++v := f.symm
  rw [a.trimmed c g (by rfl : live .even=true),trim,e,List.drop_zero,z]
  rfl

theorem region {i : Nat} (lo : 0<i) (hi : i<262144) :
    (a.program c)[i]?=some false := by
  have z := a.capacity_pos c
  have lt : i<(a.layout c).N := by change i<a.size c;rw [Alphabet.size,h];omega
  rw [Alphabet.program,Layout.program,fill,List.getElem?_ofFn,dif_pos lt]
  change some (cell (a.layout c).requests i)=some false
  rw [cell]
  cases f : (a.layout c).requests.find? (fun r => i%r.M == r.z) with
  | none => rfl
  | some r =>
    have hit := List.find?_some f
    have e : i%r.M=r.z := beq_iff_eq.mp hit
    obtain ⟨⟨l,s⟩,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some f)
    change i%l.stride a.B=l.addr a.B (a.place s) at e
    obtain ⟨n,g⟩ := l.position a.base (a.inside s) e
    have v := a.inside s
    change some (((a.payload c l s)[i/l.stride a.B]?).getD false)=some false
    by_cases d : live l=true
    · rw [h] at g v
      have even : l=.even := by
        cases l <;> simp only [Lane.offset,Lane.stride] at g <;> first | rfl | omega | cases d
      subst l
      simp only [Lane.offset,Lane.stride] at g
      have y : s≠.junk := by
        intro j
        rw [j,Alphabet.place] at g
        omega
      rw [show i/Lane.even.stride a.B=0 by rw [h,Lane.stride];omega,evenZero a c h s y]
      rfl
    unfold Alphabet.payload
    rw [if_neg d,Z,List.getElem?_replicate]
    split <;> rfl

theorem stripePrefix : stripe <+: a.program c := by
  have e : (a.program c).take 262144=stripe := by
    apply List.ext_getElem?
    intro i
    cases i with
    | zero => rw [List.getElem?_take_of_lt (by decide),firstBit a c h];rfl
    | succ i =>
      rw [stripe,List.getElem?_cons_succ,Z,List.getElem?_replicate]
      by_cases l : i<262143
      · rw [if_pos l,List.getElem?_take_of_lt (by omega),region a c h (by omega) (by omega)]
      rw [if_neg l,List.getElem?_eq_none (by rw [List.length_take];omega)]
  exact e ▸ List.take_prefix 262144 (a.program c)

theorem lead {x : α} {v : List α} (f : a.place (.cell true x)=86) :
    banner <+: a.input c (x::v) := by
  obtain ⟨z,g⟩ := stripePrefix a c h
  rw [Alphabet.input,Alphabet.raw,mark,List.cons_append,Alphabet.tape_cons,Alphabet.block,frame,f,←g]
  unfold banner
  simp only [List.append_assoc]
  exact ⟨_,rfl⟩

end

theorem compactHead {Q : Type} (s : Two.Config Q) :
    ∃v,Twin.compact s=.token s.pc (some true)::v := by
  obtain ⟨r,u⟩ := Nat.exists_eq_add_of_le (Nat.two_pow_pos s.x)
  rw [Twin.compact,Twin.load,Twin.initial,u,Nat.add_comm 1,List.replicate_succ,
    List.cons_append,List.map_cons,List.cons_append]
  exact ⟨_,rfl⟩

theorem stem (p : Two.CM.Table) (s : Two.CM.State) : banner <+: packed p s := by
  let m := Universal.initial (Two.CM.program p) (Two.CM.start p s)
  obtain ⟨v,h⟩ := compactHead m
  have pre : (Twin.symbols Universal.size).place (.cell true (.token m.pc (some true)))=86 := by
    rw [Alphabet.place,show (Twin.symbols Universal.size).id=Twin.idOf from rfl,Twin.idOf]
    change 4+3*(9*Universal.entry.val+0)+1=86
    rw [Universal.entry_eq]
  change banner <+: (Twin.symbols Universal.size).input (Twin.controller Universal.program) (Twin.compact m)
  rw [h]
  exact lead _ _ Twin.Fixed.base pre

def commonTape := Weave.input banner

theorem prefixRaw (p : Two.CM.Table) (s : Two.CM.State) : commonTape <+: raw p s := by
  obtain ⟨v,h⟩ := stem p s
  change Weave.input banner <+: Weave.input (packed p s)
  rw [←h]
  exact ⟨Weave.input v,(List.flatMap_append ..).symm⟩

theorem commonLength : commonTape.length=2097840 := by
  rw [commonTape,Weave.length,banner,List.length_append,stripe,List.length_cons,Z_length,Z_length]

end Rule30.TrackFlag.Fixed
