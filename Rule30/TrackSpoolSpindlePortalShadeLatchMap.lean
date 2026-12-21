import Rule30.TrackSpoolSpindlePortalShadeLatchEdit

/-!
Every assignment on the four states takes exactly 47 ticks
and 68 new rays. Each table row packs 16 short programs, indexed
low-first by four successive output pairs. The kernel checks the
width, duration and all four responses of each of the 256 entries.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Latch
variable {x s : Tape} {n i j k t l w d r : Nat} {a b : Bool} {v : Trace}
variable {q : State}
variable {g u : List Op} {swap : Bool} {z : List Bool}
open Grid.Revisit.ClockRail.Machine

abbrev Map := State → State

def code (f : Map) :=
  (f ⟨false,false⟩).val+4*(f ⟨true,false⟩).val+
    16*(f ⟨false,true⟩).val+64*(f ⟨true,true⟩).val

theorem State.limit (q : State) : q.val<4 := by
  rcases q with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem bound (f : Map) : code f<256 := by
  have a := (f ⟨false,false⟩).limit
  have b := (f ⟨true,false⟩).limit
  have c := (f ⟨false,true⟩).limit
  have d := (f ⟨true,true⟩).limit
  unfold code;omega

theorem State.unique {p q : State} (h : p.val=q.val) : p=q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> revert h <;> decide

theorem equal {f h : Map} (e : code f=code h) (q : State) : f q=h q := by
  have a := (f ⟨false,false⟩).limit
  have b := (f ⟨true,false⟩).limit
  have c := (f ⟨false,true⟩).limit
  have d := (f ⟨true,true⟩).limit
  have a' := (h ⟨false,false⟩).limit
  have b' := (h ⟨true,false⟩).limit
  have c' := (h ⟨false,true⟩).limit
  have d' := (h ⟨true,true⟩).limit
  unfold code at e
  apply State.unique
  rcases q with ⟨u,v⟩
  cases u <;> cases v <;> omega

def rowCode : Nat → Nat
  | 0 => 0x75849000854980074289900078542000856820005a8490005726800057842000742850005742800075689000775960007859600057896000775420007a542
  | 1 => 0x79982644444292007499790075442605444426006898290444997900057497000752760054427600742a220074279200075726005744260007427500077526
  | 2 => 0x854449008742290001542200842729000875490005726a006827920005a97600142299000576790446829200057967000827650026a9720057444200057849
  | 3 => 0x74292a002979760007597600726792000587490082682900005154000854270074927900051499007682920075449600076579008499720007574200078549
  | 4 => 0x75286054444490005268700075749444442290068989200429287005744490079972604499726000742a50007276500754449044299760074272200077549
  | 5 => 0x56a8200428928000752a60007549800052868000549a8005442a600544498007499a9000542780005427a00742a29007492820005768200742a9200075682
  | 6 => 0x444289204467299004979270000516500446752000576a200492a970068279900282726006a2972000542a70444997200051429000682750054442700057286
  | 7 => 0x7549a0005287600056a9700076752005467960054428600059767000154290042a9790042827200799a960074997200767299000015650007542700742892
  | 8 => 0x8544260008752600001554008499790087429200058497002682720026a9790001549900052767000576890057449600085276000572670005797600057826
  | 9 => 0x444282900544497004282790005149204449272000549a7006a2979000576720028997600499a970054442a0026879200005156004928270449979600446589
  | 10 => 0x567980008a54904449982000852680008a5260005497a000576a9000586a900544428005449a6000542a80005986800842982000584280068989900057968
  | 11 => 0x88549000567270444979200542676004972720008a54204467292008742220054467900446795002868294444429900058796000875960544444200849829
  | 12 => 0x726a5000587260076729200076572005442670084298900051422000842750007679500005615000759860007579600742927008427990075444200078526
  | 13 => 0x76a52005446720042a97200749272044422970449982600282796000015560042a297009767920007542a0444279900075497000154920079979600742829
  | 14 => 0x88526004972790054672600058742004927270008a59600544976000875420005428704449279004289890544449600058967008742994444422200085689
  | 15 => 0x567a200088542007492a9000765a900088596004979890005672800854442000759a60005976800056a890007542800726a92008544960074998200075842
  | _ => 0

def op : Nat → Op
  | 1 => .turn
  | 2 => .toggle
  | 3 => .merge
  | 4 => .idle
  | 5 => .parity
  | 6 => .negate
  | 7 => .borrow
  | 8 => .imply
  | 9 => .cycle
  | _ => .both

def unpack : Nat → Nat → List Op
  | 0,_ => []
  | k+1,x => if x=0 then [] else op (x%16)::unpack k (x/16)

def script (j : Nat) :=
  unpack 8 ((rowCode (j/16) >>> (32*(j%16)))%2^32)

def verified (j : Nat) :=
  let v := script j
  width v==68 && ticks v==47 && code (eval v)==j

set_option maxHeartbeats 22000000 in
theorem checked : ∀j : Fin 256,verified j.val=true := by
  decide +kernel

def compile (f : Map) := script (code f)

theorem correct (f : Map) :
    width (compile f)=68 ∧ ticks (compile f)=47 ∧ ∀q,eval (compile f) q=f q := by
  have p := checked ⟨code f,bound f⟩
  simp only [verified,Bool.and_eq_true,beq_iff_eq] at p
  exact ⟨p.1.1,p.1.2,equal p.2⟩

end Latch
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
